import GadgetInterface
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Pairing

namespace Zeta.Configuration
noncomputable section
open Finset
open scoped Classical BigOperators

namespace BlockEncoding

/-- Labels above every marked point, unique for each old coordinate and gadget point. -/
def tag (U : Finset Nat) (i x : Nat) := U.sup id + 1 + Nat.pair i x

theorem tag_out (U : Finset Nat) (i x : Nat) : tag U i x ∉ U := by
  intro h
  have hh : tag U i x ≤ U.sup id := Finset.le_sup (f := id) h
  unfold tag at hh
  omega

theorem tag_inj (U : Finset Nat) {i x j y : Nat} :
    tag U i x = tag U j y ↔ i = j ∧ x = y := by
  simp only [tag, Nat.add_left_cancel_iff, Nat.pair_eq_pair]

/-- The raw coding uses one disjoint labelled block per outside coordinate. -/
def pack (U E A : Finset Nat) (v : E → Finset Nat) : Finset Nat :=
  (A ∩ U) ∪ univ.biUnion (fun i : E => (v i).image (tag U i))

theorem mem_pack {U E A : Finset Nat} {v : E → Finset Nat} {z : Nat} :
    z ∈ pack U E A v ↔ z ∈ A ∩ U ∨ ∃ i : E, ∃ x ∈ v i, tag U i x = z := by
  simp [pack]

theorem read_tag (U E A : Finset Nat) (v : E → Finset Nat) (i : E) (x : Nat) :
    tag U i x ∈ pack U E A v ↔ x ∈ v i := by
  rw [mem_pack]
  constructor
  · rintro (h | ⟨j,y,hy,he⟩)
    · exact (tag_out U i x (mem_inter.mp h).2).elim
    · obtain ⟨hj, rfl⟩ := (tag_inj U).mp he
      have : j = i := Subtype.ext hj
      simpa [this] using hy
  · exact fun h => Or.inr ⟨i,x,h,rfl⟩

theorem read_local (U E A : Finset Nat) (v : E → Finset Nat) :
    pack U E A v ∩ U = A ∩ U := by
  ext x
  constructor
  · intro h
    obtain ⟨ha,hu⟩ := mem_inter.mp h
    rcases mem_pack.mp ha with h | ⟨i,y,_,rfl⟩
    · exact h
    · exact (tag_out _ _ _ hu).elim
  · intro h
    exact mem_inter.mpr ⟨mem_pack.mpr (Or.inl h),(mem_inter.mp h).2⟩

theorem pack_injective (U E A : Finset Nat) : Function.Injective (pack U E A) := by
  intro v w h
  funext i
  ext x
  rw [← read_tag U E A v i x, ← read_tag U E A w i x,h]

theorem pack_union (U E A B : Finset Nat) (v w : E → Finset Nat) :
    pack U E (A ∪ B) (fun i => v i ∪ w i) = pack U E A v ∪ pack U E B w := by
  ext z
  simp only [mem_pack, mem_union, mem_inter]
  aesop

variable {r : ℝ} (g : BalancedGadget r)

/-- Values in an individual block are chosen independently in the indicated layer. -/
def layer (A : Finset Nat) (i : Nat) : Family := if i ∈ A then g.high else g.low

theorem card_layer (A : Finset Nat) (i : Nat) : (layer g A i).card = g.low.card := by
  by_cases h : i ∈ A <;> simp [layer,h,g.balance]

theorem layer_union {A B : Finset Nat} {i : Nat} {X Y : Finset Nat}
    (hx : X ∈ layer g A i) (hy : Y ∈ layer g B i) :
    X ∪ Y ∈ layer g (A ∪ B) i := by
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [layer,ha,hb] at hx hy ⊢
  · exact g.high_union _ hx _ (mem_union_right _ hy)
  · exact g.high_union _ hx _ (mem_union_left _ hy)
  · rw [union_comm]
    exact g.high_union _ hy _ (mem_union_left _ hx)
  · exact g.low_union _ hx _ hy

def assignments (E A : Finset Nat) :=
  Fintype.piFinset fun i : E => layer g A i

def fiberRows (U E A : Finset Nat) : Family :=
  (assignments g E A).image (pack U E A)

theorem fiber_card (U E A : Finset Nat) :
    (fiberRows g U E A).card = g.low.card ^ E.card := by
  rw [fiberRows,card_image_of_injective _ (pack_injective _ _ _)]
  simp [assignments,Fintype.card_piFinset,card_layer]

/-- The Boolean readout recognizes each complete high block, even after upper trimming. -/
def read (U E B : Finset Nat) : Finset Nat :=
  B ∩ U ∪ E.filter fun i => ∃ H ∈ g.high, ∀ x, x ∈ H ↔ tag U i x ∈ B

theorem read_pack (U E A : Finset Nat) (v : E → Finset Nat)
    (hv : v ∈ assignments g E A) (hcov : A ⊆ U ∪ E) :
    read g U E (pack U E A v) = A := by
  ext i
  simp only [read,read_local,mem_union,mem_inter,mem_filter]
  constructor
  · rintro (⟨ha,_⟩ | ⟨hi,H,hH,he⟩)
    · exact ha
    · let j : E := ⟨i,hi⟩
      have eq : H = v j := by
        ext x
        exact (he x).trans (read_tag U E A v j x)
      have hh := Fintype.mem_piFinset.mp hv j
      by_contra hn
      have hl : v j ∈ g.low := by simpa [layer,j,hn] using hh
      exact Finset.disjoint_left.mp g.disjoint hl (eq ▸ hH)
  · intro ha
    rcases mem_union.mp (hcov ha) with hu | hi
    · exact Or.inl ⟨ha,hu⟩
    · let j : E := ⟨i,hi⟩
      have hh := Fintype.mem_piFinset.mp hv j
      exact Or.inr ⟨hi,v j,by simpa [layer,j,ha] using hh,fun x => (read_tag U E A v j x).symm⟩


/-- A one-coordinate event in the Cartesian product has its layer frequency. -/
theorem product_event {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → Family) (i : I) (x : Nat)
    (hb : (((s i).filter fun H => x ∈ H).card : ℝ) ≤ r * (s i).card) :
    (((Fintype.piFinset s).filter fun v => x ∈ v i).card : ℝ) ≤
      r * (Fintype.piFinset s).card := by
  let t := (s i).filter fun H => x ∈ H
  have he : (Fintype.piFinset s).filter (fun v => x ∈ v i) =
      Fintype.piFinset (Function.update s i t) := by
    rw [Fintype.piFinset_update_eq_filter_piFinset_mem s i (filter_subset _ _)]
    ext v
    simp only [mem_filter, t, Fintype.mem_piFinset]
    exact ⟨fun ⟨h,hx⟩ => ⟨h,h i,hx⟩,fun ⟨h,_,hx⟩ => ⟨h,hx⟩⟩
  have hu : (fun j => (Function.update s i t j).card) =
      Function.update (fun j => (s j).card) i t.card := by
    funext j
    by_cases h : j = i <;> simp [Function.update,h]
  rw [he,Fintype.card_piFinset,Fintype.card_piFinset,hu,
      prod_update_of_mem (mem_univ _),prod_eq_mul_prod_diff_singleton (mem_univ i)]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem fiber_bound (U E A : Finset Nat) (i : E) (x : Nat) :
    (((fiberRows g U E A).filter fun B => tag U i x ∈ B).card : ℝ) ≤
      r * (fiberRows g U E A).card := by
  rw [fiberRows,filter_image,card_image_of_injective _ (pack_injective _ _ _),
    card_image_of_injective _ (pack_injective _ _ _)]
  simp only [read_tag]
  apply product_event (r := r) (fun j : E => layer g A j) i x
  by_cases h : (i : Nat) ∈ A
  · simpa [layer,h,g.balance] using g.high_bound x
  · simpa [layer,h] using g.low_bound x

/-- Each old row is contained in the union of the marked and replaced coordinates. -/
theorem covered (F : Family) (U : Finset Nat) {A : Finset Nat} (hA : A ∈ F) :
    A ⊆ U ∪ (support F \ U) := by
  intro x hx
  by_cases hu : x ∈ U
  · exact mem_union_left _ hu
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨A,hA,hx⟩,hu⟩)

theorem read_fiber {U E A B : Finset Nat} (hb : B ∈ fiberRows g U E A)
    (hcov : A ⊆ U ∪ E) : read g U E B = A := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  exact read_pack _ _ _ _ _ hv hcov

theorem union_fiber {U E A B P Q : Finset Nat}
    (hp : P ∈ fiberRows g U E A) (hq : Q ∈ fiberRows g U E B) :
    P ∪ Q ∈ fiberRows g U E (A ∪ B) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
  refine mem_image.mpr ⟨fun i => v i ∪ w i,?_,pack_union ..⟩
  exact Fintype.mem_piFinset.mpr fun i =>
    layer_union g (Fintype.mem_piFinset.mp hv i) (Fintype.mem_piFinset.mp hw i)

end BlockEncoding
open BlockEncoding

set_option maxHeartbeats 1500000 in
/-- Simultaneous substitution of all outside coordinates, over actual natural-number labels. -/
def assemble (U : Finset Nat) (F : Family)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {r : ℝ} (hr : 0 ≤ r) (g : BalancedGadget r) :
    BlockLift U F r := by
  let E := support F \ U
  let pieces := fiberRows g U E
  let G := F.biUnion pieces
  let d := read g U E
  have hd : ∀ A ∈ F, ∀ B ∈ pieces A, d B = A :=
    fun _ hA _ hB => read_fiber g hB (covered _ U hA)
  have sep : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint (pieces A) (pieces B) := by
    intro A ha B hb hn
    apply Finset.disjoint_left.mpr
    intro P hp hq
    exact hn ((hd A ha P hp).symm.trans (hd B hb P hq))
  refine ⟨G,d,g.low.card ^ E.card,pow_pos (card_pos.mpr ⟨∅,g.empty_low⟩) _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro P hp Q hq
    obtain ⟨A,hA,hP⟩ := mem_biUnion.mp hp
    obtain ⟨B,hB,hQ⟩ := mem_biUnion.mp hq
    exact mem_biUnion.mpr ⟨A ∪ B,hF _ hA _ hB,union_fiber _ hP hQ⟩
  · intro P hp
    obtain ⟨A,hA,hP⟩ := mem_biUnion.mp hp
    rwa [hd _ hA _ hP]
  · intro P hp Q hq
    obtain ⟨A,hA,hP⟩ := mem_biUnion.mp hp
    obtain ⟨B,hB,hQ⟩ := mem_biUnion.mp hq
    rw [hd _ hA _ hP,hd _ hB _ hQ]
    exact hd _ (hF _ hA _ hB) _ (union_fiber g hP hQ)
  · intro A ha
    have he : G.filter (fun B => d B = A) = pieces A := by
      ext B
      constructor
      · intro h
        obtain ⟨hb,heq⟩ := mem_filter.mp h
        obtain ⟨P,hP,hpb⟩ := mem_biUnion.mp hb
        have h : P = A := (hd _ hP _ hpb).symm.trans heq
        exact h ▸ hpb
      · exact fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,ha,h⟩,hd _ ha _ h⟩
    rw [he]
    exact fiber_card g _ _ _
  · intro P hp
    obtain ⟨A,ha,hP⟩ := mem_biUnion.mp hp
    rw [hd _ ha _ hP]
    obtain ⟨v,_,rfl⟩ := mem_image.mp hP
    exact read_local .. 
  · intro P hPU
    constructor
    · intro hp
      obtain ⟨A,hA,hP⟩ := mem_biUnion.mp hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hP
      have he : ∀ i : E, v i = ∅ := by
        intro i
        apply eq_empty_iff_forall_not_mem.mpr
        intro x hx
        exact tag_out U i x (hPU ((read_tag U E A v i x).mpr hx))
      have hAU : A ⊆ U := by
        intro i hi
        by_contra ho
        have hiE : i ∈ E := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨A,hA,hi⟩,ho⟩
        let j : E := ⟨i,hiE⟩
        have hg := Fintype.mem_piFinset.mp hv j
        have hhi : v j ∈ g.high := by simpa [layer,j,hi] using hg
        exact Finset.disjoint_left.mp g.disjoint g.empty_low (he j ▸ hhi)
      have h := read_local U E A v
      rw [inter_eq_left.mpr hPU,inter_eq_left.mpr hAU] at h
      rwa [h]
    · intro hp
      let v : E → Finset Nat := fun _ => ∅
      have hv : v ∈ assignments g E P := by
        apply Fintype.mem_piFinset.mpr
        intro i
        have hn : (i : Nat) ∉ P := fun h => (mem_sdiff.mp i.property).2 (hPU h)
        simpa [v,layer,hn] using g.empty_low
      refine mem_biUnion.mpr ⟨P,hp,mem_image.mpr ⟨v,hv,?_⟩⟩
      simp [pack,v,inter_eq_left.mpr hPU]
  · intro z hzu
    by_cases hz : ∃ i : E, ∃ x, tag U i x = z
    · obtain ⟨i,x,rfl⟩ := hz
      have hsum : (G.filter fun B => tag U i x ∈ B).card ≤
          ∑ A ∈ F, ((pieces A).filter fun B => tag U i x ∈ B).card := by
        dsimp [G]
        rw [filter_biUnion]
        exact card_biUnion_le
      have hs : (((G.filter fun B => tag U i x ∈ B).card : Nat) : ℝ) ≤
          ∑ A ∈ F, (((pieces A).filter fun B => tag U i x ∈ B).card : ℝ) := by
        exact_mod_cast hsum
      calc
        _ ≤ _ := hs
        _ ≤ ∑ A ∈ F, r * (pieces A).card := Finset.sum_le_sum fun A _ => fiber_bound g U E A i x
        _ = r * G.card := by
          rw [← Finset.mul_sum]
          congr 1
          exact_mod_cast (card_biUnion sep).symm
    · have he : G.filter (fun B => z ∈ B) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro B hb hzB
        obtain ⟨A,_,hA⟩ := mem_biUnion.mp hb
        obtain ⟨v,_,rfl⟩ := mem_image.mp hA
        rcases mem_pack.mp hzB with h | ⟨i,x,_,he⟩
        · exact hzu (mem_inter.mp h).2
        · exact hz ⟨i,x,he⟩
      rw [he]
      simp only [card_empty,Nat.cast_zero]
      exact mul_nonneg hr (Nat.cast_nonneg _)

#print axioms assemble

end
end Zeta.Configuration


