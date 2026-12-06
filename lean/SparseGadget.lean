import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Linarith
import UpperTrim
import RelabelGadget
import GadgetParameters

namespace Zeta.Sparse
noncomputable section
open Finset
variable {α : Type*} [DecidableEq α]
abbrev Rows (α : Type*) := Finset (Finset α)
def Closed (H : Rows α) : Prop := ∀ A ∈ H, ∀ B ∈ H, A ∪ B ∈ H
def occ (H : Rows α) (x : α) := (H.filter fun A => x ∈ A).card

/-- Pack a tuple of disjoint copies into a single finite set. -/
def pack {n : ℕ} (f : Fin n → Finset α) : Finset (Fin n × α) :=
  univ.biUnion fun i => (f i).image (Prod.mk i)

@[simp] theorem mem_pack {n : ℕ} (f : Fin n → Finset α) (i : Fin n) (x : α) :
    (i,x) ∈ pack f ↔ x ∈ f i := by simp [pack]

theorem pack_injective {n : ℕ} : Function.Injective (pack (α := α) (n := n)) := by
  intro f g h
  funext i
  ext x
  simp only [←mem_pack, h]

def box (n : ℕ) (H : Rows α) : Rows (Fin n × α) :=
  (Fintype.piFinset fun _ : Fin n => H).image pack

theorem mem_box {n : ℕ} {H : Rows α} {A} :
    A ∈ box n H ↔ ∃ f : Fin n → Finset α, (∀ i, f i ∈ H) ∧ pack f = A := by
  simp only [box, mem_image, Fintype.mem_piFinset]

@[simp] theorem box_card (n : ℕ) (H : Rows α) : (box n H).card = H.card ^ n := by
  rw [box, card_image_of_injective _ pack_injective, Fintype.card_piFinset_const]

theorem box_closed {H : Rows α} (h : Closed H) (n : ℕ) : Closed (box n H) := by
  intro A hA B hB
  obtain ⟨f,hf,rfl⟩ := mem_box.mp hA
  obtain ⟨g,hg,rfl⟩ := mem_box.mp hB
  apply mem_box.mpr
  refine ⟨fun i => f i ∪ g i, fun i => h _ (hf i) _ (hg i), ?_⟩
  ext ⟨i,x⟩
  simp

theorem box_empty {H : Rows α} (h : ∅ ∈ H) (n : ℕ) : ∅ ∈ box n H := by
  refine mem_box.mpr ⟨fun _ => ∅, fun _ => h, ?_⟩
  ext ⟨i,x⟩
  simp

theorem box_mono {H K : Rows α} (hs : H ⊆ K) (n : ℕ) : box n H ⊆ box n K := by
  intro A ha
  obtain ⟨f,hf,rfl⟩ := mem_box.mp ha
  exact mem_box.mpr ⟨f,fun i => hs (hf i),rfl⟩

/-- Count an arbitrary individual coordinate in an unrestricted direct power. -/
theorem box_occ {n : ℕ} (H : Rows α) (i : Fin n) (x : α) :
    occ (box n H) (i,x) = occ H x * H.card ^ (n-1) := by
  classical
  let T := H.filter fun A => x ∈ A
  let hs : Fin n → Rows α := fun _ => H
  have hT : T ⊆ H := filter_subset _ _
  have he : (box n H).filter (fun A => (i,x) ∈ A) =
      (Fintype.piFinset (Function.update hs i T)).image pack := by
    rw [Fintype.piFinset_update_eq_filter_piFinset_mem hs i hT]
    ext A
    simp only [mem_filter, mem_image, box, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨f,hf,rfl⟩,hx⟩
      exact ⟨f,⟨hf,mem_filter.mpr ⟨hf i,(mem_pack _ _ _).mp hx⟩⟩,rfl⟩
    · rintro ⟨f,⟨hf,hx⟩,rfl⟩
      exact ⟨⟨f,hf,rfl⟩,(mem_pack _ _ _).mpr (mem_filter.mp hx).2⟩
  rw [occ, he, card_image_of_injective _ pack_injective, Fintype.card_piFinset]
  have hv (j : Fin n) : (Function.update hs i T j).card =
      Function.update (fun _ => H.card) i T.card j := by
    obtain rfl | hj := eq_or_ne j i <;> simp [*, hs]
  simp_rw [hv]
  rw [prod_update_of_mem (mem_univ i), prod_const, ←erase_eq, card_erase_of_mem (mem_univ i)]
  simp [T, occ]

/-- A fresh symbol is absent in ordinary rows and present in the one added top row. -/
def plain (A : Finset α) : Finset (Option α) := A.image some
def ordinary (D : Rows α) : Rows (Option α) := D.image plain
def starTop (D : Rows α) : Finset (Option α) := insert none (plain (D.biUnion id))
def enlarged (D : Rows α) : Rows (Option α) := insert (starTop D) (ordinary D)

@[simp] theorem mem_plain (A : Finset α) (x : α) : some x ∈ plain A ↔ x ∈ A := by
  simp [plain]
@[simp] theorem none_plain (A : Finset α) : none ∉ plain A := by simp [plain]
theorem plain_injective : Function.Injective (plain (α := α)) := by
  intro A B h
  ext x
  simp only [←mem_plain, h]

theorem none_ordinary {D : Rows α} {A} (h : A ∈ ordinary D) : none ∉ A := by
  obtain ⟨B,_,rfl⟩ := mem_image.mp h
  exact none_plain _

theorem ordinary_le_top {D : Rows α} {A} (h : A ∈ ordinary D) : A ⊆ starTop D := by
  obtain ⟨B,hB,rfl⟩ := mem_image.mp h
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_insert_of_mem (mem_plain _ _ |>.mpr (mem_biUnion.mpr ⟨B,hB,hy⟩))

@[simp] theorem star_not_ordinary (D : Rows α) : starTop D ∉ ordinary D :=
  fun h => none_ordinary h (mem_insert_self ..)

@[simp] theorem ordinary_card (D : Rows α) : (ordinary D).card = D.card :=
  card_image_of_injective _ plain_injective
@[simp] theorem enlarged_card (D : Rows α) : (enlarged D).card = D.card+1 := by
  simp [enlarged]
theorem ordinary_closed {D : Rows α} (hd : Closed D) : Closed (ordinary D) := by
  intro A ha B hb
  obtain ⟨V,hV,rfl⟩ := mem_image.mp ha
  obtain ⟨W,hW,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨V ∪ W,hd _ hV _ hW,image_union ..⟩
theorem enlarged_closed {D : Rows α} (hd : Closed D) : Closed (enlarged D) := by
  intro A ha B hb
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
  · simp [enlarged]
  · rw [union_eq_left.mpr (ordinary_le_top hb)]
    exact mem_insert_self .. 
  · rw [union_eq_right.mpr (ordinary_le_top ha)]
    exact mem_insert_self ..
  · exact mem_insert_of_mem (ordinary_closed hd _ ha _ hb)

@[simp] theorem ordinary_empty {D : Rows α} (he : ∅ ∈ D) : ∅ ∈ ordinary D := by
  exact mem_image.mpr ⟨∅,he,by simp [plain]⟩

theorem ordinary_occ (D : Rows α) (x : α) : occ (ordinary D) (some x) = occ D x := by
  have he : (ordinary D).filter (fun A => some x ∈ A) = (D.filter (fun A => x ∈ A)).image plain := by
    ext A
    simp only [ordinary, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨B,hB,rfl⟩,hx⟩
      exact ⟨B,⟨hB,(mem_plain ..).mp hx⟩,rfl⟩
    · rintro ⟨B,⟨hB,hx⟩,rfl⟩
      exact ⟨⟨B,hB,rfl⟩,(mem_plain ..).mpr hx⟩
  rw [occ, he,card_image_of_injective _ plain_injective]
  rfl

theorem ordinary_occ_none (D : Rows α) : occ (ordinary D) none = 0 := by
  simp only [occ,card_eq_zero,filter_eq_empty_iff]
  exact fun _ h => none_ordinary h
theorem enlarged_occ_le (D : Rows α) (x : Option α) :
    occ (enlarged D) x ≤ occ (ordinary D) x + 1 := by
  unfold occ enlarged
  by_cases hx : x ∈ starTop D <;> simp [filter_insert,hx,card_insert_le]

/-- The complement of the unmarked subpower is upward closed in the ambient power. -/
theorem no_marker_iff {n : ℕ} {D : Rows α} {A} (h : A ∈ box n (enlarged D)) :
    A ∈ box n (ordinary D) ↔ ∀ i : Fin n, (i,none) ∉ A := by
  constructor
  · intro ha
    obtain ⟨f,hf,rfl⟩ := mem_box.mp ha
    exact fun i hi => none_ordinary (hf i) ((mem_pack ..).mp hi)
  · obtain ⟨f,hf,rfl⟩ := mem_box.mp h
    intro ha
    refine mem_box.mpr ⟨f,fun i => ?_,rfl⟩
    rcases mem_insert.mp (hf i) with hi|hi
    · exact False.elim (ha i ((mem_pack ..).mpr (hi ▸ mem_insert_self ..)))
    · exact hi

theorem marked_upper (n : ℕ) (D : Rows α) :
    Zeta.UpperTrim.UpperIn (box n (enlarged D)) (box n (enlarged D) \ box n (ordinary D)) := by
  intro A ha B hb hab
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  refine mem_sdiff.mpr ⟨hb,fun h => hn ((no_marker_iff ha).mpr ?_)⟩
  exact fun i hi => (no_marker_iff hb).mp h i (hab hi)

/-- Count after marking a rare top row and trimming the marked class. -/
theorem marked_count_arithmetic (M a A B r ε : ℝ)
    (hm : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : a ≤ r*M) (he : 0 < ε) (hbig : 4 ≤ ε*M)
    (hv : (M+1)*B ≤ (2+ε/4)*(M*A)) :
    (a+1)*B - a*A ≤ (r+ε)*(M*A) := by
  have h1 : B ≤ (2+ε/4)*A := by
    apply le_of_mul_le_mul_left _ hm
    nlinarith
  have h2 : B ≤ (ε/2)*(M*A) := by
    apply le_of_mul_le_mul_left _ (show 0 < M+1 by linarith)
    have hh : 2+ε/4 ≤ (M+1)*(ε/2) := by linarith
    exact hv.trans ((mul_le_mul_of_nonneg_right hh (mul_nonneg hm.le hA)).trans_eq (mul_assoc ..))
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_right hr hA
  have h5 := mul_le_mul_of_nonneg_right haM (mul_nonneg he.le hA)

  nlinarith

theorem occ_disjoint_le {U L P : Rows α} (hu : U ⊆ P) (hl : L ⊆ P) (hd : Disjoint U L) (x : α) :
    occ U x + occ L x ≤ occ P x := by
  unfold occ
  rw [←card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
  exact card_le_card (union_subset (filter_subset_filter _ hu) (filter_subset_filter _ hl))

open Zeta.Configuration

/-- One marked direct power, at any numerical parameters satisfying the stated inequalities. -/
theorem trim_layers (D : Rows α) (hd : Closed D) (hem : ∅ ∈ D) (r ε : ℝ) (he : 0 < ε)
    (hfreq : ∀ x, (occ D x : ℝ) ≤ r * D.card) (hr : 0 ≤ r) (k : ℕ)
    (hk : D.card ^ (k+1) ≤ (D.card+1) ^ (k+1) - D.card^(k+1))
    (hv : ((D.card+1 : ℕ) ^ (k+1) : ℝ) ≤ (2+ε/4) * (D.card : ℝ) ^ (k+1))
    (hbig : 4 ≤ ε * (D.card : ℝ)) :
    Nonempty (BalancedLayers (Fin (k+1) × Option α) (r+ε)) := by
  let O := ordinary D
  let K := enlarged D
  let L := box (k+1) O
  let P := box (k+1) K
  have hs : L ⊆ P := box_mono (subset_insert _ _) _
  have hLC : L.card = D.card^(k+1) := by simp [L,O]
  have hPC : P.card = (D.card+1)^(k+1) := by simp [P,K]
  have hnum : L.card ≤ (P \ L).card := by rwa [card_sdiff hs,hLC,hPC]
  have hp : Closed P := box_closed (enlarged_closed hd) _
  obtain ⟨U,hw,hc,hdj,hab⟩ := Zeta.UpperTrim.absorbing_layer P (P \ L) L hp
    sdiff_subset (marked_upper _ _) hnum disjoint_sdiff_self_right
  have hUP := hw.trans (sdiff_subset : P \ L ⊆ P)
  have hO (x : Option α) : (occ O x : ℝ) ≤ r * D.card := by
    cases x with
    | none => simpa [O,ordinary_occ_none] using mul_nonneg hr (Nat.cast_nonneg D.card)
    | some x => simpa [O,ordinary_occ] using hfreq x
  have hL (i : Fin (k+1)) (x : Option α) :
      occ L (i,x) = occ O x * D.card^k := by simp [L,box_occ,O]
  have hP (i : Fin (k+1)) (x : Option α) :
      occ P (i,x) ≤ (occ O x + 1) * (D.card+1)^k := by
    simp only [P, K, box_occ, enlarged_card, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (enlarged_occ_le D x)
  refine ⟨{low := L, high := U, empty_low := box_empty (ordinary_empty hem) _,
           disjoint := hdj, balance := hc, low_union := box_closed (ordinary_closed hd) _,
           high_union := fun A hA B hB => hab A hA B ((union_subset hs hUP) hB),
           low_bound := ?_, high_bound := ?_}⟩
  · rintro ⟨i,x⟩
    change (occ L (i,x) : ℝ) ≤ (r+ε)*L.card
    rw [hL, hLC]
    push_cast
    rw [pow_succ]
    have ha := mul_le_mul_of_nonneg_right (hO x) (pow_nonneg (Nat.cast_nonneg D.card) k)
    have hb := mul_nonneg he.le (pow_nonneg (Nat.cast_nonneg D.card) (k+1))
    rw [pow_succ] at hb
    nlinarith
  · rintro ⟨i,x⟩
    change (occ U (i,x) : ℝ) ≤ (r+ε)*L.card
    have hcount := (occ_disjoint_le hUP hs hdj.symm (i,x)).trans (hP i x)
    rw [hL] at hcount
    have hcount' : (occ U (i,x) : ℝ) + (occ O x : ℝ) * (D.card : ℝ)^k ≤
        ((occ O x : ℝ)+1) * ((D.card : ℝ)+1)^k := by exact_mod_cast hcount
    have ha : occ O x ≤ D.card := by
      have hh := card_le_card (filter_subset (fun A => x ∈ A) O)
      simpa only [O,ordinary_card] using hh
    have hpos : 0 < (D.card : ℝ) := by exact_mod_cast (card_pos.mpr ⟨∅,hem⟩)
    push_cast at hv
    have hv' : ((D.card:ℝ)+1) * ((D.card:ℝ)+1)^k ≤
        (2+ε/4) * ((D.card:ℝ) * (D.card:ℝ)^k) := by simpa only [pow_succ',Nat.cast_add,Nat.cast_one] using hv
    have hfin := marked_count_arithmetic _ (occ O x) _ _ r ε hpos (Nat.cast_nonneg _)
      (by exact_mod_cast ha) (pow_nonneg hpos.le k) (pow_nonneg (by linarith) k)
      (hO x) he hbig hv'
    rw [hLC]
    push_cast
    rw [pow_succ']
    linarith

theorem box_bound {H : Rows α} {r : ℝ} (hf : ∀ x, (occ H x : ℝ) ≤ r * H.card)
    (n : ℕ) (y : Fin n × α) : (occ (box n H) y : ℝ) ≤ r * (box n H).card := by
  obtain ⟨i,x⟩ := y
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    simp only [box_occ, Nat.add_sub_cancel,box_card,Nat.cast_mul,Nat.cast_pow]
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_right (hf x) (pow_nonneg (Nat.cast_nonneg H.card) k)).trans_eq
      (mul_assoc ..)

theorem template_occ (H : Family) (hH : UC H) (x : ℕ) :
    (occ H x : ℝ) ≤ globalPeak H * H.card := by
  obtain ⟨y,hy⟩ := hH.1
  obtain ⟨A,ha,_⟩ := mem_biUnion.mp hy
  have hn : (H.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (card_pos.mpr ⟨A,ha⟩))
  unfold globalPeak peak
  rw [div_mul_cancel₀ _ hn]
  by_cases hx : x ∈ support H
  · exact_mod_cast (le_sup (f := fun z => occ H z) hx)
  · have he : (H.filter fun A => x ∈ A) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro A hA hxA
      exact hx (mem_biUnion.mpr ⟨A,hA,hxA⟩)
    simp [occ,he]

/-- Every nontrivial finite union-closed template, including templates without the empty set,
produces two equally large absorbing classes with the requested pointwise bounds. -/
theorem balanced_gadget (H : Family) (hH : UC H) (ε : ℝ) (he : 0 < ε) :
    Nonempty (BalancedGadget (globalPeak H + ε)) := by
  let V := insert ∅ H
  have hV0 : ∅ ∈ V := mem_insert_self ..
  have hVH : H ⊆ V := subset_insert .. 
  have hV : Closed V := by
    intro A ha B hb
    rcases mem_insert.mp ha with rfl|ha
    · simpa using hb
    rcases mem_insert.mp hb with rfl|hb
    · simpa using hVH ha
    exact mem_insert_of_mem (hH.2 A ha B hb)
  have hm : 2 ≤ V.card := by
    obtain ⟨x,hx⟩ := hH.1
    obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
    exact one_lt_card.mpr ⟨A,hVH hA,∅,hV0,ne_empty_of_mem hxA⟩
  have hr := peak_nonneg H (support H)
  have hf (x : ℕ) : (occ V x : ℝ) ≤ globalPeak H * V.card := by
    have hh : occ V x = occ H x := by simp [V,occ,filter_insert]
    rw [hh]
    exact (template_occ H hH x).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hVH) hr)
  obtain ⟨s,t,ht,hk,hv,hbig⟩ := choose_parameters hm he
  cases t with
  | zero => omega
  | succ k =>
    let D := box s V
    have hc : D.card = V.card^s := box_card _ _
    obtain ⟨g⟩ := trim_layers D (box_closed hV _) (box_empty hV0 _) (globalPeak H) ε he
      (box_bound hf s) hr k (by simpa only [hc] using hk) (by simpa only [hc] using hv)
      (by simpa only [hc] using hbig)
    exact ⟨g.toNat (add_nonneg hr he.le)⟩

#print axioms box_occ
#print axioms marked_upper
#print axioms marked_count_arithmetic
#print axioms trim_layers
#print axioms balanced_gadget
end
end Zeta.Sparse

