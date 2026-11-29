import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1

/-! Reversing the directed path x → z → y moves one outgoing edge from x to y. -/
namespace LeafRepair

variable {V : Type*} [DecidableEq V]
open Finset

def asym (D : V → Finset V) : Prop := ∀ u v, v ∈ D u → u ∉ D v

def flip (D : V → Finset V) (x z y v : V) : Finset V :=
  if v = x then (D v).erase z
  else if v = z then insert x ((D v).erase y)
  else if v = y then insert z (D v)
  else D v

def touch [Fintype V] (D E : V → Finset V) (v : V) : Finset V :=
  univ.filter fun w => (w ∈ D v ↔ w ∉ E v) ∨ (v ∈ D w ↔ v ∉ E w)

theorem flip_mem {D : V → Finset V} {x z y : V} (hxz : x ≠ z) (hzy : z ≠ y)
    (hxy : x ≠ y) (v w : V) :
    w ∈ flip D x z y v ↔ (v = z ∧ w = x) ∨ (v = y ∧ w = z) ∨
      (w ∈ D v ∧ ¬ (v = x ∧ w = z) ∧ ¬ (v = z ∧ w = y)) := by
  by_cases hvx : v = x <;> by_cases hvz : v = z <;> by_cases hvy : v = y <;>
    simp_all [flip, Finset.mem_erase] <;> tauto

theorem flip_asym {D : V → Finset V} {x z y : V} (hD : asym D)
    (ha : z ∈ D x) (hb : y ∈ D z) (hxy : x ≠ y) : asym (flip D x z y) := by
  have hxz : x ≠ z := by rintro rfl; exact hD _ _ ha ha
  have hzy : z ≠ y := by rintro rfl; exact hD _ _ hb hb
  intro v w hvw hwv
  rw [flip_mem hxz hzy hxy] at hvw hwv
  grind [asym]

theorem flip_arc {D : V → Finset V} {x z y : V} (hD : asym D)
    (ha : z ∈ D x) (hb : y ∈ D z) (hxy : x ≠ y) {v w : V}
    (h : w ∈ flip D x z y v) : w ∈ D v ∨ v ∈ D w := by
  have hxz : x ≠ z := by rintro rfl; exact hD _ _ ha ha
  have hzy : z ≠ y := by rintro rfl; exact hD _ _ hb hb
  rw [flip_mem hxz hzy hxy] at h
  grind

theorem flip_degree {D : V → Finset V} {x z y : V} (hD : asym D)
    (ha : z ∈ D x) (hb : y ∈ D z) (hxy : x ≠ y) (v : V) :
    (flip D x z y v).card + (if v=x then 1 else 0) =
      (D v).card + (if v=y then 1 else 0) := by
  have hxz : x ≠ z := by rintro rfl; exact hD _ _ ha ha
  have hzy : z ≠ y := by rintro rfl; exact hD _ _ hb hb
  have haz := hD x z ha
  have hby := hD z y hb
  have herase : x ∉ (D z).erase y := fun h => haz (Finset.mem_of_mem_erase h)
  by_cases hvx : v = x
  · subst v
    simpa [flip, hxy] using Finset.card_erase_add_one ha
  by_cases hvz : v = z
  · subst v
    simp [flip, hvx, hzy, Finset.card_insert_of_notMem herase, Finset.card_erase_add_one hb]
  by_cases hvy : v = y
  · subst v
    simp [flip, hvx, hvz, Finset.card_insert_of_notMem hby]
  · simp [flip, hvx, hvz, hvy]

theorem flip_touch [Fintype V] {D : V → Finset V} {x z y : V} (hD : asym D)
    (ha : z ∈ D x) (hb : y ∈ D z) (hxy : x ≠ y) (v : V) :
    (touch D (flip D x z y) v).card ≤
      (if v=x then 1 else 0) + (if v=y then 1 else 0) + (if v=z then 2 else 0) := by
  have hxz : x ≠ z := by rintro rfl; exact hD _ _ ha ha
  have hzy : z ≠ y := by rintro rfl; exact hD _ _ hb hb
  have hchanges (w : V) (h : w ∈ touch D (flip D x z y) v) :
      ((v=x ∨ v=y) ∧ w=z) ∨ (v=z ∧ (w=x ∨ w=y)) := by
    simp only [touch, mem_filter, mem_univ, true_and, flip_mem hxz hzy hxy] at h
    grind
  by_cases hvx : v = x
  · have sub : touch D (flip D x z y) v ⊆ {z} := by intro w hw; have := hchanges w hw; grind
    simpa [hvx, hxz, hxy] using card_le_card sub
  by_cases hvy : v = y
  · have sub : touch D (flip D x z y) v ⊆ {z} := by intro w hw; have := hchanges w hw; grind
    simpa [hvy, Ne.symm hzy, Ne.symm hxy] using card_le_card sub
  by_cases hvz : v = z
  · have sub : touch D (flip D x z y) v ⊆ {x,y} := by intro w hw; have := hchanges w hw; grind
    simpa [hvx, hvy, hvz, hxy, Ne.symm hxz, hzy] using card_le_card sub
  · have sub : touch D (flip D x z y) v ⊆ ∅ := by intro w hw; have := hchanges w hw; grind
    simpa [hvx,hvy,hvz] using card_le_card sub

end LeafRepair

namespace LeafRepair

/-- A list of unit transfers that converts the old outdegrees to their targets.
Every vertex participates only as a source or only as a destination. -/
theorem exists_transfers {V : Type*} [Fintype V] [DecidableEq V]
    (old target : V → ℕ) (b : ℕ) (total : ∑ v, old v = ∑ v, target v)
    (up : ∀ v, old v ≤ target v + b) (down : ∀ v, target v ≤ old v + b) :
    ∃ t : List (V × V),
      (∀ e ∈ t, target e.1 < old e.1 ∧ old e.2 < target e.2) ∧
      (∀ v, (t.map Prod.fst).count v + (t.map Prod.snd).count v ≤ b) ∧
      (∀ v, old v + (t.map Prod.snd).count v = target v + (t.map Prod.fst).count v) ∧
      t.length ≤ Fintype.card V * b := by
  let copies (f : V → ℕ) := (Finset.univ : Finset V).toList.flatMap
    (fun v => List.replicate (f v) v)
  have size (f : V → ℕ) : (copies f).length = ∑ v, f v := by simp [copies]
  have freq (f : V → ℕ) (v : V) : (copies f).count v = f v := by
    simp [copies, List.count_flatMap, Function.comp_def, List.count_replicate]
  let excess (v : V) := old v - target v
  let deficit (v : V) := target v - old v
  have balance (v : V) : old v + deficit v = target v + excess v := by
    dsimp [excess, deficit]
    omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => balance v)
  simp only [Finset.sum_add_distrib, total] at hsum
  have len : (copies excess).length = (copies deficit).length := by
    rw [size, size]
    omega
  let t := (copies excess).zip (copies deficit)
  have fst : t.map Prod.fst = copies excess := List.map_fst_zip len.le
  have snd : t.map Prod.snd = copies deficit := List.map_snd_zip len.ge
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hx, hy⟩ := List.of_mem_zip he
    have x := List.count_pos_iff.mpr hx
    have y := List.count_pos_iff.mpr hy
    rw [freq] at x y
    dsimp [excess, deficit] at x y
    omega
  · intro v
    rw [fst, snd, freq, freq]
    dsimp [excess, deficit]
    have := up v
    have := down v
    omega
  · intro v
    rw [snd, fst, freq, freq]
    exact balance v
  · calc
      t.length = (copies excess).length := by simp [t, len]
      _ = ∑ v, excess v := size _
      _ ≤ ∑ _ : V, b := Finset.sum_le_sum (fun v _ => by
        have := up v
        dsimp [excess]
        omega)
      _ = Fintype.card V * b := by simp

end LeafRepair

namespace LeafRepair

open Finset

/-- A surviving two-edge path can avoid all intermediates whose workload has
reached the cap. Departures at the endpoints consume at most two exceptional sets. -/
theorem exists_middle {V : Type*} [Fintype V] [DecidableEq V]
    (D₀ D : V → Finset V) (x y : V) (h : V → ℕ) (L B R M : ℕ)
    (hL : L ≤ ((D₀ x).filter fun z => y ∈ D₀ z).card)
    (hout : ((D₀ x) \ (D x)).card ≤ B)
    (hin : ((univ.filter fun z => y ∈ D₀ z) \ (univ.filter fun z => y ∈ D z)).card ≤ B)
    (hsum : ∑ z, h z ≤ R) (hM : 0 < M) (hgood : 2 * B + R / M < L) :
    ∃ z, z ∈ D x ∧ y ∈ D z ∧ h z < M := by
  classical
  let C := (D₀ x).filter fun z => y ∈ D₀ z
  let X := D₀ x \ D x
  let Y := (univ.filter fun z => y ∈ D₀ z) \ (univ.filter fun z => y ∈ D z)
  let H := univ.filter fun z => M ≤ h z
  have hbad : H.card * M ≤ R := calc
    H.card * M = ∑ _z ∈ H, M := by simp
    _ ≤ ∑ z ∈ H, h z := sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z, h z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ ≤ R := hsum
  have hcard := (Nat.le_div_iff_mul_le hM).mpr hbad
  by_contra! hno
  have cover : C ⊆ (X ∪ Y) ∪ H := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_filter.mp hz
    by_cases hx' : z ∈ D x
    · by_cases hy' : y ∈ D z
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hno z hx' hy'⟩)
      · exact mem_union_left _ (mem_union_right _ (by simp [Y, hy, hy']))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx, hx'⟩))
  have hu := (card_le_card cover).trans (card_union_le _ _)
  have hu' := card_union_le X Y
  change L ≤ C.card at hL
  change X.card ≤ B at hout
  change Y.card ≤ B at hin
  omega

end LeafRepair

namespace LeafRepair

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_touch_triangle (D E F : V → Finset V) (v : V) :
    (touch D F v).card ≤ (touch D E v).card + (touch E F v).card := by
  have sub : touch D F v ⊆ touch D E v ∪ touch E F v := by
    intro w
    simp only [touch, mem_filter, mem_univ, true_and, mem_union]
    tauto
  exact (card_le_card sub).trans (card_union_le ..)

omit [Fintype V] in
private theorem count_cons' (l : List V) (x v : V) :
    (x :: l).count v = l.count v + (if v = x then 1 else 0) := by
  by_cases hx : v = x
  · subst x
    simp
  · simp [hx, List.count_cons_of_ne (Ne.symm hx)]

theorem route_transfers (D₀ : V → Finset V) (hD₀ : asym D₀)
    (b M : ℕ) (hM : 0 < M)
    (many : ∀ x y, x ≠ y → 2 * (b + 2*M) + Fintype.card V * b / M <
      ((D₀ x).filter (fun z => y ∈ D₀ z)).card)
    (t : List (V × V)) (distinct : ∀ e ∈ t, e.1 ≠ e.2)
    (budget : ∀ v, (t.map Prod.fst).count v + (t.map Prod.snd).count v ≤ b)
    (length_bound : t.length ≤ Fintype.card V * b) :
    ∃ (D : V → Finset V) (middle : V → ℕ), asym D ∧
      (∀ v w, w ∈ D v → w ∈ D₀ v ∨ v ∈ D₀ w) ∧
      (∑ v, middle v) = t.length ∧ (∀ v, middle v ≤ M) ∧
      (∀ v, (touch D₀ D v).card ≤
        (t.map Prod.fst).count v + (t.map Prod.snd).count v + 2 * middle v) ∧
      ∀ v, (D v).card + (t.map Prod.fst).count v =
        (D₀ v).card + (t.map Prod.snd).count v := by
  induction t with
  | nil =>
    refine ⟨D₀, fun _ => 0, hD₀, fun _ _ h => Or.inl h, by simp, by simp, ?_, by simp⟩
    simp [touch]
  | cons e t ih =>
    rcases e with ⟨x,y⟩
    have hxy : x ≠ y := distinct (x,y) (by simp)
    have ht (v : V) : (t.map Prod.fst).count v + (t.map Prod.snd).count v ≤ b := by
      have hv := budget v
      simp only [List.map_cons, List.count_cons] at hv
      omega
    have htlen : t.length ≤ Fintype.card V * b := by simpa using Nat.le_of_succ_le length_bound
    obtain ⟨D, h, hD, hedge, hsum, hmid, hchange, hdegree⟩ :=
      ih (fun e he => distinct e (by simp [he])) ht htlen
    have htouch v : (touch D₀ D v).card ≤ b + 2*M := by
      have hh := hchange v
      have h1 := ht v
      have h2 := hmid v
      omega
    have lostOut : ((D₀ x) \ (D x)).card ≤ b + 2*M := by
      apply (card_le_card (t := touch D₀ D x) ?_).trans (htouch x)
      intro w hw
      obtain ⟨ha, hb⟩ := mem_sdiff.mp hw
      simp [touch, ha, hb]
    have lostIn : ((univ.filter (fun z => y ∈ D₀ z)) \ (univ.filter (fun z => y ∈ D z))).card ≤
        b + 2*M := by
      apply (card_le_card (t := touch D₀ D y) ?_).trans (htouch y)
      intro w hw
      simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hw
      simp [touch, hw.1, hw.2]
    obtain ⟨z, hz₁, hz₂, hz⟩ := exists_middle D₀ D x y h
      (((D₀ x).filter (fun z => y ∈ D₀ z)).card) (b+2*M) (Fintype.card V*b) M
      le_rfl lostOut lostIn (hsum.le.trans htlen) hM (many x y hxy)
    let h' := fun v : V => h v + (if v = z then 1 else 0)
    refine ⟨flip D x z y, h', flip_asym hD hz₁ hz₂ hxy, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      rcases flip_arc hD hz₁ hz₂ hxy huv with h₁ | h₂
      · exact hedge u v h₁
      · exact (hedge v u h₂).symm
    · simp [h', sum_add_distrib, hsum]
    · intro v
      by_cases he : v = z
      · subst v
        simpa [h'] using hz
      · simpa [h', he] using hmid v
    · intro v
      have htri := card_touch_triangle D₀ D (flip D x z y) v
      have hflip := flip_touch hD hz₁ hz₂ hxy v
      have hold := hchange v
      apply htri.trans ((Nat.add_le_add hold hflip).trans ?_)
      simp only [List.map_cons, count_cons', h']
      by_cases hm : v = z
      · rw [if_pos hm, if_pos hm]
        omega
      · rw [if_neg hm, if_neg hm]
        omega
    · intro v
      have hnew := flip_degree hD hz₁ hz₂ hxy v
      have hold := hdegree v
      simp only [List.map_cons, count_cons']
      omega

theorem balanced_orientation (D : V → Finset V) (w : V → ℕ) (b M : ℕ) (hM : 0 < M)
    (hD : asym D) (htot : (∑ u, (D u).card) = ∑ u, w u)
    (hdev : ∀ u, (D u).card ≤ w u + b ∧ w u ≤ (D u).card + b)
    (hpaths : ∀ x y, x ≠ y → 2 * (b+2*M) + Fintype.card V*b/M <
      (univ.filter (fun z => z ∈ D x ∧ y ∈ D z)).card) :
    ∃ E : V → Finset V, asym E ∧ (∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) ∧
      (∀ u, (E u).card = w u) ∧ (∀ u, (touch D E u).card ≤ b+2*M) := by
  obtain ⟨t, ht, hbudget, heq, hlen⟩ :=
    exists_transfers (fun u => (D u).card) w b htot (fun u => (hdev u).1) (fun u => (hdev u).2)
  have hne (e : V × V) (he : e ∈ t) : e.1 ≠ e.2 := by
    obtain ⟨h₁,h₂⟩ := ht e he
    intro h
    rw [h] at h₁
    omega
  have hp x y (hxy : x ≠ y) := hpaths x y hxy
  have hfilter x y : (univ.filter (fun z => z ∈ D x ∧ y ∈ D z)) =
      ((D x).filter (fun z => y ∈ D z)) := by ext z; simp
  obtain ⟨E,h,ha,hs,_,hm,hd,ho⟩ :=
    route_transfers D hD b M hM (fun x y hxy => hfilter x y ▸ hp x y hxy) t hne hbudget hlen
  refine ⟨E, ha, hs, ?_, ?_⟩
  · intro u
    have h₁ := heq u
    have h₂ := ho u
    omega
  · intro u
    have h₁ := hd u
    have h₂ := hm u
    have h₃ := hbudget u
    omega

end LeafRepair

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1.H2 := by
  intro n D w b M hM ha ht hd hp
  apply LeafRepair.balanced_orientation D w b M hM ha ht hd
  simpa only [Fintype.card_fin] using hp
