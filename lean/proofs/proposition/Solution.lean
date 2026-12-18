import Mathlib
import Target

private lemma oddFubini_no_consec_leaders {n : ℕ} (r : Fin n → Fin n)
    (hinc : ∀ i j : Fin n, i < j →
      oddFubiniIsRunLeader r i → oddFubiniIsRunLeader r j → r i < r j)
    (p i : Fin n) (hpi : p.val + 1 = i.val)
    (hp : oddFubiniIsRunLeader r p) (hi : oddFubiniIsRunLeader r i) : False := by
  have hlt : p < i := Fin.lt_def.mpr (by omega)
  have h1 : r p < r i := hinc p i hlt hp hi
  have h2 : r i ≤ r p := hi p hpi
  exact not_lt_of_ge h2 h1

private lemma oddFubini_leaders_eq_evens {j : ℕ} (S : Finset (Fin (2 * j + 1)))
    (hcard : S.card = j + 1)
    (hno : ∀ p i : Fin (2 * j + 1), p.val + 1 = i.val → p ∈ S → i ∉ S) :
    ∀ i : Fin (2 * j + 1), i ∈ S ↔ i.val % 2 = 0 := by
  let f : Fin (2 * j + 1) → Fin (j + 1) := fun i => ⟨i.val / 2, by omega⟩
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val hab
    by_contra hne
    have hvalne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    have hcases : a.val + 1 = b.val ∨ b.val + 1 = a.val := by omega
    rcases hcases with h1 | h2
    · exact hno a b h1 ha hb
    · exact hno b a h2 hb ha
  have himg_card : (S.image f).card = Fintype.card (Fin (j + 1)) := by
    rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
  have himg_univ : S.image f = Finset.univ := Finset.eq_univ_of_card _ himg_card
  have hbucket : ∀ t : Fin (j + 1), ∃ a ∈ S, a.val / 2 = t.val := by
    intro t
    have ht : t ∈ S.image f := by rw [himg_univ]; exact Finset.mem_univ t
    rcases Finset.mem_image.mp ht with ⟨a, ha, hfa⟩
    exact ⟨a, ha, congrArg Fin.val hfa⟩
  have heven_mem : ∀ d : ℕ, d ≤ j → (⟨2 * (j - d), by omega⟩ : Fin (2 * j + 1)) ∈ S := by
    intro d
    induction d with
    | zero =>
      intro _
      rcases hbucket ⟨j, by omega⟩ with ⟨a, ha, hdiv⟩
      dsimp only at hdiv
      have hav : a = ⟨2 * (j - 0), by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [← hav]
    | succ d ih =>
      intro hd
      have hprev : (⟨2 * (j - d), by omega⟩ : Fin (2 * j + 1)) ∈ S := ih (by omega)
      have hodd_not : (⟨2 * (j - (d + 1)) + 1, by omega⟩ : Fin (2 * j + 1)) ∉ S := by
        intro hmem
        exact hno ⟨2 * (j - (d + 1)) + 1, by omega⟩ ⟨2 * (j - d), by omega⟩
          (by dsimp only; omega) hmem hprev
      rcases hbucket ⟨j - (d + 1), by omega⟩ with ⟨a, ha, hdiv⟩
      dsimp only at hdiv
      have hor : a.val = 2 * (j - (d + 1)) ∨ a.val = 2 * (j - (d + 1)) + 1 := by omega
      rcases hor with h1 | h2
      · have hav : a = ⟨2 * (j - (d + 1)), by omega⟩ := Fin.ext h1
        rwa [← hav]
      · exfalso
        have hav : a = ⟨2 * (j - (d + 1)) + 1, by omega⟩ := Fin.ext h2
        rw [hav] at ha
        exact hodd_not ha
  intro i
  constructor
  · intro hi
    by_contra hmod
    have hodd : i.val % 2 = 1 := by omega
    let t := i.val / 2
    have ht : t < j := by omega
    have hmem : (⟨2 * t, by omega⟩ : Fin (2 * j + 1)) ∈ S := by
      have h := heven_mem (j - t) (by omega)
      have heq : (⟨2 * (j - (j - t)), by omega⟩ : Fin (2 * j + 1)) = ⟨2 * t, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [heq] at h
    exact hno ⟨2 * t, by omega⟩ i (by dsimp only; omega) hmem hi
  · intro hmod
    let t := i.val / 2
    have h := heven_mem (j - t) (by omega)
    have heq : (⟨2 * (j - (j - t)), by omega⟩ : Fin (2 * j + 1)) = i :=
      Fin.ext (by dsimp only; omega)
    rwa [heq] at h

private lemma oddFubini_even_chain {j : ℕ} (r : Fin (2 * j + 1) → Fin (2 * j + 1))
    (hstep : ∀ t : Fin j, r ⟨2 * t.val, by omega⟩ < r ⟨2 * t.val + 2, by omega⟩) :
    ∀ a b : ℕ, (ha : a < b) → (hb : b ≤ j) →
      r ⟨2 * a, by omega⟩ < r ⟨2 * b, by omega⟩ := by
  intro a b ha hb
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hEq : a = b
    · subst hEq
      exact hstep ⟨a, by omega⟩
    · have h1 : r ⟨2 * a, by omega⟩ < r ⟨2 * b, by omega⟩ := ih (by omega) (by omega)
      have h2 : r ⟨2 * b, by omega⟩ < r ⟨2 * b + 2, by omega⟩ := hstep ⟨b, by omega⟩
      exact lt_trans h1 h2

private lemma oddFubini_valid_ranking_iff {j : ℕ} (r : Fin (2 * j + 1) → Fin (2 * j + 1))
    [DecidablePred (oddFubiniIsRunLeader r)] :
    (oddFubiniIsRanking r ∧
      (∀ i k : Fin (2 * j + 1), i < k →
        oddFubiniIsRunLeader r i → oddFubiniIsRunLeader r k → r i < r k) ∧
      (Finset.univ.filter (oddFubiniIsRunLeader r)).card = j + 1) ↔
    (oddFubiniIsRanking r ∧
      (∀ t : Fin j, r ⟨2 * t.val, by omega⟩ < r ⟨2 * t.val + 2, by omega⟩) ∧
      (∀ t : Fin j, r ⟨2 * t.val + 2, by omega⟩ ≤ r ⟨2 * t.val + 1, by omega⟩)) := by
  constructor
  · rintro ⟨hrank, hinc, hcard⟩
    have hS := oddFubini_leaders_eq_evens (Finset.univ.filter (oddFubiniIsRunLeader r)) hcard
      (by
        intro p i hpi hp hi
        rw [Finset.mem_filter] at hp hi
        exact oddFubini_no_consec_leaders r hinc p i hpi hp.2 hi.2)
    refine ⟨hrank, ?_, ?_⟩
    · intro t
      have h1 : oddFubiniIsRunLeader r ⟨2 * t.val, by omega⟩ := by
        have hm := (hS ⟨2 * t.val, by omega⟩).mpr (by dsimp only; omega)
        exact (Finset.mem_filter.mp hm).2
      have h2 : oddFubiniIsRunLeader r ⟨2 * t.val + 2, by omega⟩ := by
        have hm := (hS ⟨2 * t.val + 2, by omega⟩).mpr (by dsimp only; omega)
        exact (Finset.mem_filter.mp hm).2
      exact hinc _ _ (Fin.lt_def.mpr (by dsimp only; omega)) h1 h2
    · intro t
      have h2 : oddFubiniIsRunLeader r ⟨2 * t.val + 2, by omega⟩ := by
        have hm := (hS ⟨2 * t.val + 2, by omega⟩).mpr (by dsimp only; omega)
        exact (Finset.mem_filter.mp hm).2
      exact h2 ⟨2 * t.val + 1, by omega⟩ rfl
  · rintro ⟨hrank, hstep, hodd⟩
    have hlead : ∀ i : Fin (2 * j + 1), oddFubiniIsRunLeader r i ↔ i.val % 2 = 0 := by
      intro i
      constructor
      · intro hi
        by_contra hmod
        let t : Fin j := ⟨i.val / 2, by omega⟩
        have hlt : r ⟨2 * t.val, by omega⟩ < r ⟨2 * t.val + 2, by omega⟩ := hstep t
        have hle : r ⟨2 * t.val + 2, by omega⟩ ≤ r ⟨2 * t.val + 1, by omega⟩ := hodd t
        have hi_eq : i = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
        have hle2 : r i ≤ r ⟨2 * t.val, by omega⟩ := hi ⟨2 * t.val, by omega⟩ (by dsimp only [t]; omega)
        have hr_eq : r i = r ⟨2 * t.val + 1, by omega⟩ := congrArg r hi_eq
        rw [hr_eq] at hle2
        exact not_lt_of_ge (le_trans hle hle2) hlt
      · intro hmod p hpi
        have hpos : 0 < i.val := by omega
        let t : Fin j := ⟨i.val / 2 - 1, by omega⟩
        have hi_eq : i = ⟨2 * t.val + 2, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
        have hp_eq : p = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
        have hri : r i = r ⟨2 * t.val + 2, by omega⟩ := congrArg r hi_eq
        have hrp : r p = r ⟨2 * t.val + 1, by omega⟩ := congrArg r hp_eq
        rw [hri, hrp]
        exact hodd t
    refine ⟨hrank, ?_, ?_⟩
    · intro i k hik hi hk
      have him := (hlead i).mp hi
      have hkm := (hlead k).mp hk
      have hlt : i.val / 2 < k.val / 2 := by
        have : i.val < k.val := Fin.lt_def.mp hik
        omega
      have hchain := oddFubini_even_chain r hstep (i.val / 2) (k.val / 2) hlt (by omega)
      have hi_eq : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hk_eq : k = ⟨2 * (k.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hri : r i = r ⟨2 * (i.val / 2), by omega⟩ := congrArg r hi_eq
      have hrk : r k = r ⟨2 * (k.val / 2), by omega⟩ := congrArg r hk_eq
      rw [hri, hrk]
      exact hchain
    · have hfilt : Finset.univ.filter (oddFubiniIsRunLeader r) =
          Finset.univ.image (fun t : Fin (j + 1) => (⟨2 * t.val, by omega⟩ : Fin (2 * j + 1))) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hlead]
        constructor
        · intro hmod
          exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨t, rfl⟩
          dsimp only
          omega
      rw [hfilt, Finset.card_image_of_injective]
      · exact Fintype.card_fin (j + 1)
      · intro a b hab
        have hv : 2 * a.val = 2 * b.val := congrArg Fin.val hab
        exact Fin.ext (by omega)

private def oddFubiniValidWeak {j b : ℕ} (g : Fin (2 * j) → Fin b) : Prop :=
  Function.Surjective g ∧
  (∀ t : ℕ, (h : t + 1 < j) →
    g ⟨2 * t + 1, by omega⟩ < g ⟨2 * (t + 1) + 1, by omega⟩) ∧
  (∀ t : Fin j, g ⟨2 * t.val + 1, by omega⟩ ≤ g ⟨2 * t.val, by omega⟩)

private noncomputable def oddFubiniWeakCount (j b : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun g : Fin (2 * j) → Fin b => oddFubiniValidWeak g).card

private lemma oddFubini_rankIn_lt {α : Type*} [LinearOrder α] (V : Finset α)
    {x y : α} (hx : x ∈ V) (hxy : x < y) :
    (V.filter (· < x)).card < (V.filter (· < y)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hxy⟩
  · intro heq
    have hx2 : x ∈ V.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← heq, Finset.mem_filter] at hx2
    exact lt_irrefl x hx2.2

private lemma oddFubini_rankIn_lt_card {α : Type*} [LinearOrder α] (V : Finset α)
    {x : α} (hx : x ∈ V) :
    (V.filter (· < x)).card < V.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · exact Finset.filter_subset _ _
  · intro heq
    have hx2 : x ∈ V.filter (· < x) := by rw [heq]; exact hx
    rw [Finset.mem_filter] at hx2
    exact lt_irrefl x hx2.2

private lemma oddFubini_rankIn_lt_iff {α : Type*} [LinearOrder α] (V : Finset α)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) :
    (V.filter (· < x)).card < (V.filter (· < y)).card ↔ x < y := by
  constructor
  · intro hlt
    rcases lt_trichotomy x y with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (oddFubini_rankIn_lt V hy h)).elim
  · exact oddFubini_rankIn_lt V hx

private lemma oddFubini_rankIn_surj {α : Type*} [LinearOrder α] (V : Finset α) :
    ∀ k : Fin V.card, ∃ x ∈ V, (V.filter (· < x)).card = k.val := by
  let f : V → Fin V.card := fun x => ⟨(V.filter (· < x.val)).card, oddFubini_rankIn_lt_card V x.prop⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hv : (V.filter (· < a.val)).card = (V.filter (· < b.val)).card := congrArg Fin.val hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact (ne_of_lt (oddFubini_rankIn_lt V a.prop h) hv).elim
    · exact Subtype.ext h
    · exact (ne_of_gt (oddFubini_rankIn_lt V b.prop h) hv).elim
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_coe, Fintype.card_fin]⟩
  intro k
  rcases hbij.2 k with ⟨x, hx⟩
  exact ⟨x.val, x.prop, congrArg Fin.val hx⟩

private lemma oddFubini_strictCount_eq_sum_weakCount (j : ℕ) :
    oddFubiniStrictCount (2 * j + 1) (j + 1) =
      Finset.sum (Finset.range (2 * j + 1)) (fun b => oddFubiniWeakCount j b) := by
  classical
  let R := Finset.univ.filter fun r : Fin (2 * j + 1) → Fin (2 * j + 1) =>
    oddFubiniIsRanking r ∧
    (∀ t : Fin j, r ⟨2 * t.val, by omega⟩ < r ⟨2 * t.val + 2, by omega⟩) ∧
    (∀ t : Fin j, r ⟨2 * t.val + 2, by omega⟩ ≤ r ⟨2 * t.val + 1, by omega⟩)
  have hLHS : oddFubiniStrictCount (2 * j + 1) (j + 1) = R.card := by
    unfold oddFubiniStrictCount
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R]
    exact oddFubini_valid_ranking_iff r
  rw [hLHS]
  let tailImg : (Fin (2 * j + 1) → Fin (2 * j + 1)) → Finset (Fin (2 * j + 1)) :=
    fun r => Finset.univ.image (fun i : Fin (2 * j) => r ⟨i.val + 1, by omega⟩)
  have htail_le : ∀ r, (tailImg r).card < 2 * j + 1 := by
    intro r
    have h1 : (tailImg r).card ≤ (Finset.univ : Finset (Fin (2 * j))).card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hR : R.card = (R.filter (fun r => (tailImg r).card ∈ Finset.range (2 * j + 1))).card := by
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨h, htail_le r⟩, fun h => h.1⟩
  rw [hR]
  rw [← Finset.sum_card_fiberwise_eq_card_filter (s := R) (t := Finset.range (2 * j + 1))
    (g := fun r => (tailImg r).card)]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_range] at hb
  unfold oddFubiniWeakCount
  apply Finset.card_bij
    (fun (r : Fin (2 * j + 1) → Fin (2 * j + 1)) (hr : r ∈ R.filter (fun r => (tailImg r).card = b)) =>
      fun i : Fin (2 * j) =>
        (⟨((tailImg r).filter (· < r ⟨i.val + 1, by omega⟩)).card, by
          have hmem : r ⟨i.val + 1, by omega⟩ ∈ tailImg r :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have hcard : (tailImg r).card = b := (Finset.mem_filter.mp hr).2
          rw [← hcard]
          exact oddFubini_rankIn_lt_card (tailImg r) hmem⟩ : Fin b))
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrR, hcard⟩
    rcases Finset.mem_filter.mp hrR with ⟨_, hrank, hstep, hodd⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro k
      have hk : k.val < (tailImg r).card := by omega
      rcases oddFubini_rankIn_surj (tailImg r) ⟨k.val, hk⟩ with ⟨x, hx, hxk⟩
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact ⟨i, Fin.ext hxk⟩
    · intro t ht
      have hm1 : r ⟨(2 * t + 1) + 1, by omega⟩ ∈ tailImg r :=
        Finset.mem_image.mpr ⟨⟨2 * t + 1, by omega⟩, Finset.mem_univ _, rfl⟩
      have hm2 : r ⟨(2 * (t + 1) + 1) + 1, by omega⟩ ∈ tailImg r :=
        Finset.mem_image.mpr ⟨⟨2 * (t + 1) + 1, by omega⟩, Finset.mem_univ _, rfl⟩
      rw [Fin.lt_def]
      dsimp only
      rw [oddFubini_rankIn_lt_iff (tailImg r) hm1 hm2]
      exact hstep ⟨t + 1, ht⟩
    · intro t
      have hm1 : r ⟨(2 * t.val + 1) + 1, by omega⟩ ∈ tailImg r :=
        Finset.mem_image.mpr ⟨⟨2 * t.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
      have hm2 : r ⟨2 * t.val + 1, by omega⟩ ∈ tailImg r :=
        Finset.mem_image.mpr ⟨⟨2 * t.val, by omega⟩, Finset.mem_univ _, rfl⟩
      rw [Fin.le_def]
      dsimp only
      have hle : r ⟨2 * t.val + 2, by omega⟩ ≤ r ⟨2 * t.val + 1, by omega⟩ := hodd t
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact le_of_lt ((oddFubini_rankIn_lt_iff (tailImg r) hm1 hm2).mpr hlt)
      · exact le_of_eq (by rw [heq])
  · intro r1 hr1 r2 hr2 hEq
    rcases Finset.mem_filter.mp hr1 with ⟨hr1R, hcard1⟩
    rcases Finset.mem_filter.mp hr2 with ⟨hr2R, hcard2⟩
    rcases Finset.mem_filter.mp hr1R with ⟨_, hrank1, hstep1, hodd1⟩
    rcases Finset.mem_filter.mp hr2R with ⟨_, hrank2, hstep2, hodd2⟩
    have h0_min1 : ∀ p : Fin (2 * j + 1), p.val ≠ 0 → r1 ⟨0, by omega⟩ < r1 p := by
      intro p hp
      by_cases hmod : p.val % 2 = 0
      · have hchain := oddFubini_even_chain r1 hstep1 0 (p.val / 2) (by omega) (by omega)
        have hp_eq : p = ⟨2 * (p.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hrp : r1 p = r1 ⟨2 * (p.val / 2), by omega⟩ := congrArg r1 hp_eq
        rw [hrp]
        exact hchain
      · let t : Fin j := ⟨p.val / 2, by omega⟩
        have hchain := oddFubini_even_chain r1 hstep1 0 (t.val + 1) (by omega) (by omega)
        have hle := hodd1 t
        have hp_eq : p = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
        have hrp : r1 p = r1 ⟨2 * t.val + 1, by omega⟩ := congrArg r1 hp_eq
        rw [hrp]
        exact lt_of_lt_of_le hchain hle
    have h0_min2 : ∀ p : Fin (2 * j + 1), p.val ≠ 0 → r2 ⟨0, by omega⟩ < r2 p := by
      intro p hp
      by_cases hmod : p.val % 2 = 0
      · have hchain := oddFubini_even_chain r2 hstep2 0 (p.val / 2) (by omega) (by omega)
        have hp_eq : p = ⟨2 * (p.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hrp : r2 p = r2 ⟨2 * (p.val / 2), by omega⟩ := congrArg r2 hp_eq
        rw [hrp]
        exact hchain
      · let t : Fin j := ⟨p.val / 2, by omega⟩
        have hchain := oddFubini_even_chain r2 hstep2 0 (t.val + 1) (by omega) (by omega)
        have hle := hodd2 t
        have hp_eq : p = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp only [t]; omega)
        have hrp : r2 p = r2 ⟨2 * t.val + 1, by omega⟩ := congrArg r2 hp_eq
        rw [hrp]
        exact lt_of_lt_of_le hchain hle
    have hlt_iff : ∀ p q : Fin (2 * j + 1), r1 p < r1 q ↔ r2 p < r2 q := by
      intro p q
      by_cases hp0 : p.val = 0
      · have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
        rw [hp_eq]
        by_cases hq0 : q.val = 0
        · have hq_eq : q = ⟨0, by omega⟩ := Fin.ext hq0
          rw [hq_eq]
          simp
        · exact iff_of_true (h0_min1 q hq0) (h0_min2 q hq0)
      · by_cases hq0 : q.val = 0
        · have hq_eq : q = ⟨0, by omega⟩ := Fin.ext hq0
          rw [hq_eq]
          have h1 : ¬ r1 p < r1 ⟨0, by omega⟩ := not_lt_of_gt (h0_min1 p hp0)
          have h2 : ¬ r2 p < r2 ⟨0, by omega⟩ := not_lt_of_gt (h0_min2 p hp0)
          exact iff_of_false h1 h2
        · let p' : Fin (2 * j) := ⟨p.val - 1, by omega⟩
          let q' : Fin (2 * j) := ⟨q.val - 1, by omega⟩
          have hp_eq : p = ⟨p'.val + 1, by omega⟩ := Fin.ext (by dsimp only [p']; omega)
          have hq_eq : q = ⟨q'.val + 1, by omega⟩ := Fin.ext (by dsimp only [q']; omega)
          have hr1p : r1 p = r1 ⟨p'.val + 1, by omega⟩ := congrArg r1 hp_eq
          have hr1q : r1 q = r1 ⟨q'.val + 1, by omega⟩ := congrArg r1 hq_eq
          have hr2p : r2 p = r2 ⟨p'.val + 1, by omega⟩ := congrArg r2 hp_eq
          have hr2q : r2 q = r2 ⟨q'.val + 1, by omega⟩ := congrArg r2 hq_eq
          rw [hr1p, hr1q, hr2p, hr2q]
          have hm1p : r1 ⟨p'.val + 1, by omega⟩ ∈ tailImg r1 :=
            Finset.mem_image.mpr ⟨p', Finset.mem_univ _, rfl⟩
          have hm1q : r1 ⟨q'.val + 1, by omega⟩ ∈ tailImg r1 :=
            Finset.mem_image.mpr ⟨q', Finset.mem_univ _, rfl⟩
          have hm2p : r2 ⟨p'.val + 1, by omega⟩ ∈ tailImg r2 :=
            Finset.mem_image.mpr ⟨p', Finset.mem_univ _, rfl⟩
          have hm2q : r2 ⟨q'.val + 1, by omega⟩ ∈ tailImg r2 :=
            Finset.mem_image.mpr ⟨q', Finset.mem_univ _, rfl⟩
          rw [← oddFubini_rankIn_lt_iff (tailImg r1) hm1p hm1q,
              ← oddFubini_rankIn_lt_iff (tailImg r2) hm2p hm2q]
          have hpEq := congrArg (fun fn => (fn p').val) hEq
          have hqEq := congrArg (fun fn => (fn q').val) hEq
          dsimp only at hpEq hqEq
          rw [hpEq, hqEq]
    funext i
    apply Fin.ext
    rw [hrank1 i, hrank2 i]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_iff]
  · intro g hg
    rcases Finset.mem_filter.mp hg with ⟨_, hsurj, hstep, hodd⟩
    let f : Fin (2 * j + 1) → Fin (b + 1) := fun i =>
      if h : i.val = 0 then ⟨0, by omega⟩
      else ⟨(g ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
    let r : Fin (2 * j + 1) → Fin (2 * j + 1) := fun i =>
      ⟨(Finset.univ.filter fun p : Fin (2 * j + 1) => f p < f i).card, by
        have hlt : (Finset.univ.filter fun p : Fin (2 * j + 1) => f p < f i).card <
            (Finset.univ : Finset (Fin (2 * j + 1))).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hi : i ∈ Finset.univ.filter (fun p => f p < f i) := by rw [heq]; exact Finset.mem_univ i
          rw [Finset.mem_filter] at hi
          exact lt_irrefl _ hi.2
        rwa [Finset.card_univ, Fintype.card_fin] at hlt⟩
    have hr_lt_iff : ∀ p q : Fin (2 * j + 1), r p < r q ↔ f p < f q := by
      intro p q
      constructor
      · intro hlt
        rcases lt_trichotomy (f p) (f q) with h | h | h
        · exact h
        · exfalso
          have heq : r p = r q := by
            apply Fin.ext
            dsimp only [r]
            rw [h]
          exact ne_of_lt hlt heq
        · exfalso
          have hgt : r q < r p := by
            rw [Fin.lt_def]
            dsimp only [r]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz => by
              rw [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, lt_trans hz.2 h⟩, ?_⟩
            intro heq
            have hq : q ∈ Finset.univ.filter (fun z => f z < f p) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [← heq, Finset.mem_filter] at hq
            exact lt_irrefl _ hq.2
          exact lt_asymm hlt hgt
      · intro hlt
        rw [Fin.lt_def]
        dsimp only [r]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => by
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hlt⟩, ?_⟩
        intro heq
        have hp : p ∈ Finset.univ.filter (fun z => f z < f q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [← heq, Finset.mem_filter] at hp
        exact lt_irrefl _ hp.2
    have hr_eq_iff : ∀ p q : Fin (2 * j + 1), r p = r q ↔ f p = f q := by
      intro p q
      constructor
      · intro heq
        rcases lt_trichotomy (f p) (f q) with h | h | h
        · exact (ne_of_lt ((hr_lt_iff p q).mpr h) heq).elim
        · exact h
        · exact (ne_of_gt ((hr_lt_iff q p).mpr h) heq).elim
      · intro heq
        apply Fin.ext
        dsimp only [r]
        rw [heq]
    have htail_card : (tailImg r).card = b := by
      have hbij : (tailImg r).card = (Finset.univ : Finset (Fin b)).card := by
        apply Finset.card_bij (fun (x : Fin (2 * j + 1)) (hx : x ∈ tailImg r) =>
          g (Classical.choose (Finset.mem_image.mp hx)))
        · intro _ _; exact Finset.mem_univ _
        · intro x1 hx1 x2 hx2 hEq
          have hc1 := Classical.choose_spec (Finset.mem_image.mp hx1)
          have hc2 := Classical.choose_spec (Finset.mem_image.mp hx2)
          rw [← hc1.2, ← hc2.2, hr_eq_iff]
          apply Fin.ext
          dsimp only [f]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          exact congrArg (fun y : Fin b => y.val + 1) hEq
        · intro y _
          rcases hsurj y with ⟨i, hi⟩
          refine ⟨r ⟨i.val + 1, by omega⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
          have hc := Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : r ⟨i.val + 1, by omega⟩ ∈ tailImg r))
          have hfEq := (hr_eq_iff _ _).mp hc.2
          have hv := congrArg Fin.val hfEq
          dsimp only [f] at hv
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Fin.val_mk] at hv
          exact Fin.ext (by rw [← hi]; omega)
      rwa [Finset.card_univ, Fintype.card_fin] at hbij
    have hrR : r ∈ R := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro i
        change (Finset.univ.filter fun p : Fin (2 * j + 1) => f p < f i).card =
          (Finset.univ.filter fun p : Fin (2 * j + 1) => r p < r i).card
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr_lt_iff]
      · intro t
        rw [hr_lt_iff]
        by_cases ht0 : t.val = 0
        · dsimp only [f]
          simp only [ht0, Nat.mul_zero, ↓reduceDIte, Fin.lt_def]
          exact Nat.zero_lt_succ _
        · dsimp only [f]
          have h1 : ¬ (2 * t.val = 0) := by omega
          have h2 : ¬ (2 * t.val + 2 = 0) := by omega
          simp only [h1, h2, ↓reduceDIte, Fin.lt_def]
          have hst := hstep (t.val - 1) (by omega)
          have he1 : (⟨2 * t.val - 1, by omega⟩ : Fin (2 * j)) = ⟨2 * (t.val - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * t.val + 2 - 1, by omega⟩ : Fin (2 * j)) = ⟨2 * ((t.val - 1) + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [he1, he2]
          exact Nat.add_lt_add_right (Fin.lt_def.mp hst) 1
      · intro t
        have hle : f ⟨2 * t.val + 2, by omega⟩ ≤ f ⟨2 * t.val + 1, by omega⟩ := by
          dsimp only [f]
          have h1 : ¬ (2 * t.val + 2 = 0) := by omega
          have h2 : ¬ (2 * t.val + 1 = 0) := by omega
          simp only [h1, h2, ↓reduceDIte, Fin.le_def]
          have hod := hodd t
          have he1 : (⟨2 * t.val + 2 - 1, by omega⟩ : Fin (2 * j)) = ⟨2 * t.val + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * t.val + 1 - 1, by omega⟩ : Fin (2 * j)) = ⟨2 * t.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [he1, he2]
          exact Nat.add_le_add_right (Fin.le_def.mp hod) 1
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact le_of_lt ((hr_lt_iff _ _).mpr hlt)
        · exact le_of_eq ((hr_eq_iff _ _).mpr heq)
    refine ⟨r, Finset.mem_filter.mpr ⟨hrR, htail_card⟩, ?_⟩
    funext i
    apply Fin.ext
    dsimp only
    have hfilt_card : ((tailImg r).filter (· < r ⟨i.val + 1, by omega⟩)).card =
        (Finset.univ.filter (fun y : Fin b => y < g i)).card := by
      apply Finset.card_bij (fun (x : Fin (2 * j + 1)) (hx : x ∈ (tailImg r).filter (· < r ⟨i.val + 1, by omega⟩)) =>
        g (Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hx).1)))
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hximg, hxlt⟩
        have hc := Classical.choose_spec (Finset.mem_image.mp hximg)
        rw [← hc.2, hr_lt_iff] at hxlt
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hv := Fin.lt_def.mp hxlt
        dsimp only [f] at hv
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Fin.val_mk] at hv
        exact Fin.lt_def.mpr (by omega)
      · intro x1 hx1 x2 hx2 hEq
        have hc1 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx1).1)
        have hc2 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx2).1)
        rw [← hc1.2, ← hc2.2, hr_eq_iff]
        apply Fin.ext
        dsimp only [f]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        exact congrArg (fun y : Fin b => y.val + 1) hEq
      · intro y hy
        have hylt : y < g i := (Finset.mem_filter.mp hy).2
        rcases hsurj y with ⟨k, hk⟩
        have hmem : r ⟨k.val + 1, by omega⟩ ∈ (tailImg r).filter (· < r ⟨i.val + 1, by omega⟩) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩
          rw [hr_lt_iff]
          dsimp only [f]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, Fin.lt_def]
          rw [hk]
          exact Nat.add_lt_add_right (Fin.lt_def.mp hylt) 1
        refine ⟨r ⟨k.val + 1, by omega⟩, hmem, ?_⟩
        have hc := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hmem).1)
        have hfEq := (hr_eq_iff _ _).mp hc.2
        have hv := congrArg Fin.val hfEq
        dsimp only [f] at hv
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Fin.val_mk] at hv
        exact Fin.ext (by rw [← hk]; omega)
    rw [hfilt_card]
    have hfin_lt : (Finset.univ.filter (fun y : Fin b => y < g i)).card = (g i).val := by
      have heq : Finset.univ.filter (fun y : Fin b => y < g i) =
          (Finset.range (g i).val).attach.image (fun x => (⟨x.val, by
            have := Finset.mem_range.mp x.prop; omega⟩ : Fin b)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Subtype.exists, Finset.mem_range]
        constructor
        · intro hlt
          exact ⟨y.val, Fin.lt_def.mp hlt, Fin.ext rfl⟩
        · rintro ⟨v, hv, rfl⟩
          exact Fin.lt_def.mpr hv
      rw [heq, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a c hac
        exact Subtype.ext (congrArg Fin.val hac)
    exact hfin_lt

private lemma oddFubini_weak_chain {j b : ℕ} (g : Fin (2 * j) → Fin b)
    (hstep : ∀ t : ℕ, (h : t + 1 < j) →
      g ⟨2 * t + 1, by omega⟩ < g ⟨2 * (t + 1) + 1, by omega⟩) :
    ∀ a c : ℕ, (ha : a < c) → (hc : c < j) →
      g ⟨2 * a + 1, by omega⟩ < g ⟨2 * c + 1, by omega⟩ := by
  intro a c ha hc
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hEq : a = c
    · subst hEq
      exact hstep a hc
    · exact lt_trans (ih (by omega) (by omega)) (hstep c hc)

private lemma oddFubiniWeakCount_eq_zero_of_lt {j b : ℕ} (h : b < j) :
    oddFubiniWeakCount j b = 0 := by
  classical
  unfold oddFubiniWeakCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g _ hg
  rcases hg with ⟨_, hstep, _⟩
  let f : Fin j → Fin b := fun t => g ⟨2 * t.val + 1, by omega⟩
  have hinj : Function.Injective f := by
    intro a c hac
    rcases lt_trichotomy a.val c.val with hlt | heq | hgt
    · exact (ne_of_lt (oddFubini_weak_chain g hstep a.val c.val hlt c.isLt) hac).elim
    · exact Fin.ext heq
    · exact (ne_of_gt (oddFubini_weak_chain g hstep c.val a.val hgt a.isLt) hac).elim
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma oddFubiniWeakCount_one_one : oddFubiniWeakCount 1 1 = 1 := by
  classical
  unfold oddFubiniWeakCount
  have heq : (Finset.univ.filter fun g : Fin (2 * 1) → Fin 1 => oddFubiniValidWeak g) =
      {fun _ => ⟨0, by omega⟩} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      funext i
      exact Subsingleton.elim _ _
    · rintro rfl
      refine ⟨fun y => ⟨⟨0, by omega⟩, Subsingleton.elim _ _⟩, ?_, ?_⟩
      · intro t ht; omega
      · intro t; exact le_rfl
  rw [heq, Finset.card_singleton]

private lemma oddFubiniWeakCount_one_two : oddFubiniWeakCount 1 2 = 1 := by
  classical
  unfold oddFubiniWeakCount
  let g0 : Fin (2 * 1) → Fin 2 := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have heq : (Finset.univ.filter fun g : Fin (2 * 1) → Fin 2 => oddFubiniValidWeak g) = {g0} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hsurj, _, hodd⟩
      have hle : g ⟨1, by omega⟩ ≤ g ⟨0, by omega⟩ := hodd ⟨0, by omega⟩
      rcases hsurj ⟨0, by omega⟩ with ⟨i0, hi0⟩
      rcases hsurj ⟨1, by omega⟩ with ⟨i1, hi1⟩
      have h10 : (g ⟨1, by omega⟩).val = 0 := by
        have hlt : (g ⟨1, by omega⟩).val ≤ (g ⟨0, by omega⟩).val := Fin.le_def.mp hle
        have hi0c : i0.val = 0 ∨ i0.val = 1 := by omega
        rcases hi0c with h | h
        · have heq : i0 = ⟨0, by omega⟩ := Fin.ext h
          rw [heq] at hi0
          have hv : (g ⟨0, by omega⟩).val = 0 := congrArg Fin.val hi0
          omega
        · have heq : i0 = ⟨1, by omega⟩ := Fin.ext h
          rw [heq] at hi0
          exact congrArg Fin.val hi0
      have h01 : (g ⟨0, by omega⟩).val = 1 := by
        have hi1c : i1.val = 0 ∨ i1.val = 1 := by omega
        rcases hi1c with h | h
        · have heq : i1 = ⟨0, by omega⟩ := Fin.ext h
          rw [heq] at hi1
          exact congrArg Fin.val hi1
        · have heq : i1 = ⟨1, by omega⟩ := Fin.ext h
          rw [heq] at hi1
          have hv : (g ⟨1, by omega⟩).val = 1 := congrArg Fin.val hi1
          omega
      funext i
      have hic : i.val = 0 ∨ i.val = 1 := by omega
      rcases hic with h | h
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h
        rw [hi]
        apply Fin.ext
        dsimp only [g0]
        simpa using h01
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h
        rw [hi]
        apply Fin.ext
        dsimp only [g0]
        simpa using h10
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · intro y
        have hy : y.val = 0 ∨ y.val = 1 := by omega
        rcases hy with h | h
        · exact ⟨⟨1, by omega⟩, Fin.ext (by dsimp only [g0]; simp [h])⟩
        · exact ⟨⟨0, by omega⟩, Fin.ext (by dsimp only [g0]; simp [h])⟩
      · intro t ht; omega
      · intro t
        have ht : t = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst ht
        dsimp only [g0]
        decide
  rw [heq, Finset.card_singleton]

private lemma oddFubini_validWeak_min {m c : ℕ} (g : Fin (2 * (m + 1)) → Fin (c + 2))
    (hg : oddFubiniValidWeak g) :
    g ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
    ∀ i : Fin (2 * m), 0 < (g ⟨i.val + 2, by omega⟩).val := by
  rcases hg with ⟨hsurj, hstep, hodd⟩
  have hgt : ∀ i : Fin (2 * m), g ⟨1, by omega⟩ < g ⟨i.val + 2, by omega⟩ := by
    intro i
    by_cases hmod : i.val % 2 = 0
    · let t := i.val / 2
      have hchain : g ⟨1, by omega⟩ < g ⟨2 * (t + 1) + 1, by omega⟩ :=
        oddFubini_weak_chain g hstep 0 (t + 1) (by omega) (by omega)
      have hle : g ⟨2 * (t + 1) + 1, by omega⟩ ≤ g ⟨2 * (t + 1), by omega⟩ := hodd ⟨t + 1, by omega⟩
      have heq : (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (t + 1), by omega⟩ :=
        Fin.ext (by dsimp only [t]; omega)
      rw [heq]
      exact lt_of_lt_of_le hchain hle
    · let t := i.val / 2
      have hchain : g ⟨1, by omega⟩ < g ⟨2 * (t + 1) + 1, by omega⟩ :=
        oddFubini_weak_chain g hstep 0 (t + 1) (by omega) (by omega)
      have heq : (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (t + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp only [t]; omega)
      rw [heq]
      exact hchain
  have hle_all : ∀ k : Fin (2 * (m + 1)), g ⟨1, by omega⟩ ≤ g k := by
    intro k
    by_cases hk0 : k.val = 0
    · have hk0e : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk0e]
      exact hodd ⟨0, by omega⟩
    · by_cases hk1 : k.val = 1
      · have hk1e : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hk1e]
      · have heq : k = ⟨(k.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hlt := hgt ⟨k.val - 2, by omega⟩
        rw [← heq] at hlt
        exact le_of_lt hlt
  rcases hsurj ⟨0, by omega⟩ with ⟨k0, hk0⟩
  have h10 : g ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    have hle := hle_all k0
    rw [hk0] at hle
    exact Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hle))
  refine ⟨h10, fun i => ?_⟩
  have hlt := hgt i
  rw [h10] at hlt
  exact Fin.lt_def.mp hlt

private lemma oddFubiniWeakCount_succ (m c : ℕ) :
    oddFubiniWeakCount (m + 1) (c + 2) =
      (c + 2) * oddFubiniWeakCount m (c + 1) + (c + 1) * oddFubiniWeakCount m c := by
  classical
  unfold oddFubiniWeakCount
  let S := Finset.univ.filter fun g : Fin (2 * (m + 1)) → Fin (c + 2) => oddFubiniValidWeak g
  let P : (Fin (2 * (m + 1)) → Fin (c + 2)) → Prop := fun g =>
    g ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨ ∃ i : Fin (2 * m), g ⟨i.val + 2, by omega⟩ = g ⟨0, by omega⟩
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := P)]
  congr 1
  · let S1 := Finset.univ.filter fun h : Fin (2 * m) → Fin (c + 1) => oddFubiniValidWeak h
    have hprod : (c + 2) * S1.card = ((Finset.univ : Finset (Fin (c + 2))) ×ˢ S1).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    symm
    apply Finset.card_bij
      (fun (vh : Fin (c + 2) × (Fin (2 * m) → Fin (c + 1))) _ =>
        fun k : Fin (2 * (m + 1)) =>
          if h0 : k.val = 0 then vh.1
          else if h1 : k.val = 1 then ⟨0, by omega⟩
          else ⟨(vh.2 ⟨k.val - 2, by omega⟩).val + 1, by omega⟩)
    · rintro ⟨v, h⟩ hvh
      have hh : oddFubiniValidWeak h := (Finset.mem_filter.mp (Finset.mem_product.mp hvh).2).2
      rcases hh with ⟨hsurj, hstep, hodd⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · intro y
        by_cases hy0 : y.val = 0
        · exact ⟨⟨1, by omega⟩, Fin.ext (by dsimp only; simp [hy0])⟩
        · rcases hsurj ⟨y.val - 1, by omega⟩ with ⟨i, hi⟩
          refine ⟨⟨i.val + 2, by omega⟩, Fin.ext ?_⟩
          have hv : (h i).val = y.val - 1 := congrArg Fin.val hi
          dsimp only
          have hne0 : ¬ (i.val + 2 = 0) := by omega
          have hne1 : ¬ (i.val + 2 = 1) := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have heq : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
          rw [heq]
          omega
      · intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          dsimp only
          simp only [Nat.mul_zero, zero_add, one_ne_zero, ↓reduceDIte, Nat.add_eq_zero_iff,
            and_false, Fin.lt_def]
          exact Nat.zero_lt_succ _
        · dsimp only
          have hn1 : ¬ (2 * t + 1 = 0) := by omega
          have hn2 : ¬ (2 * t + 1 = 1) := by omega
          have hn3 : ¬ (2 * (t + 1) + 1 = 0) := by omega
          have hn4 : ¬ (2 * (t + 1) + 1 = 1) := by omega
          simp only [hn1, hn2, hn3, hn4, ↓reduceDIte, Fin.lt_def]
          have hst := hstep (t - 1) (by omega)
          have he1 : (⟨2 * t + 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (t - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * (t + 1) + 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * ((t - 1) + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [he1, he2]
          exact Nat.add_lt_add_right (Fin.lt_def.mp hst) 1
      · intro t
        by_cases ht0 : t.val = 0
        · dsimp only
          simp [ht0]
        · dsimp only
          have hn1 : ¬ (2 * t.val + 1 = 0) := by omega
          have hn2 : ¬ (2 * t.val + 1 = 1) := by omega
          have hn3 : ¬ (2 * t.val = 0) := by omega
          have hn4 : ¬ (2 * t.val = 1) := by omega
          simp only [hn1, hn2, hn3, hn4, ↓reduceDIte, Fin.le_def]
          have hod := hodd ⟨t.val - 1, by omega⟩
          have he1 : (⟨2 * t.val + 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (t.val - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * t.val - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (t.val - 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [he1, he2]
          exact Nat.add_le_add_right (Fin.le_def.mp hod) 1
      · dsimp only [P]
        simp only [↓reduceDIte]
        by_cases hv0 : v.val = 0
        · left; exact Fin.ext hv0
        · right
          rcases hsurj ⟨v.val - 1, by omega⟩ with ⟨i, hi⟩
          refine ⟨i, Fin.ext ?_⟩
          have hne0 : ¬ (i.val + 2 = 0) := by omega
          have hne1 : ¬ (i.val + 2 = 1) := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have heq : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
          rw [heq]
          have hv : (h i).val = v.val - 1 := congrArg Fin.val hi
          omega
    · rintro ⟨v1, h1⟩ _ ⟨v2, h2⟩ _ hEq
      have hv : v1 = v2 := by
        have := congrFun hEq ⟨0, by omega⟩
        simpa using this
      have hh : h1 = h2 := by
        funext i
        have := congrFun hEq ⟨i.val + 2, by omega⟩
        have hne0 : ¬ (i.val + 2 = 0) := by omega
        have hne1 : ¬ (i.val + 2 = 1) := by omega
        simp only [hne0, hne1, ↓reduceDIte] at this
        have hval := congrArg Fin.val this
        dsimp only at hval
        have heq : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
        rw [heq] at hval
        exact Fin.ext (by omega)
      exact Prod.ext hv hh
    · intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hgS, hgP⟩
      have hgV : oddFubiniValidWeak g := (Finset.mem_filter.mp hgS).2
      have ⟨h10, hgt0⟩ := oddFubini_validWeak_min g hgV
      rcases hgV with ⟨hsurj, hstep, hodd⟩
      let h : Fin (2 * m) → Fin (c + 1) := fun i => ⟨(g ⟨i.val + 2, by omega⟩).val - 1, by omega⟩
      have hhV : oddFubiniValidWeak h := by
        refine ⟨?_, ?_, ?_⟩
        · intro y
          rcases hsurj ⟨y.val + 1, by omega⟩ with ⟨k, hk⟩
          have hk1 : k.val ≠ 1 := by
            intro h1
            have : k = ⟨1, by omega⟩ := Fin.ext h1
            rw [this, h10] at hk
            have := congrArg Fin.val hk
            dsimp only at this
            omega
          by_cases hk0 : k.val = 0
          · have hk0e : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [hk0e] at hk
            rcases hgP with h0 | ⟨i, hi⟩
            · rw [h0] at hk
              have := congrArg Fin.val hk
              dsimp only at this
              omega
            · refine ⟨i, Fin.ext ?_⟩
              dsimp only [h]
              rw [hi, hk]
              dsimp only
              omega
          · refine ⟨⟨k.val - 2, by omega⟩, Fin.ext ?_⟩
            dsimp only [h]
            have hke : (⟨k.val - 2 + 2, by omega⟩ : Fin (2 * (m + 1))) = k :=
              Fin.ext (by dsimp only; omega)
            rw [hke, hk]
            dsimp only
            omega
        · intro t ht
          rw [Fin.lt_def]
          dsimp only [h]
          have hst := hstep (t + 1) (by omega)
          have hgt1 := hgt0 ⟨2 * t + 1, by omega⟩
          have he1 : (⟨2 * t + 1 + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (t + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * (t + 1) + 1 + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * ((t + 1) + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [he1, he2]
          have := Fin.lt_def.mp hst
          rw [he1] at hgt1
          omega
        · intro t
          rw [Fin.le_def]
          dsimp only [h]
          have hod := hodd ⟨t.val + 1, by omega⟩
          have he1 : (⟨2 * t.val + 1 + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (t.val + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * t.val + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (t.val + 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [he1, he2]
          have hle := Fin.le_def.mp hod
          dsimp only at hle
          omega
      refine ⟨(g ⟨0, by omega⟩, h), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhV⟩⟩, ?_⟩
      funext k
      by_cases hk0 : k.val = 0
      · have hk0e : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk0e]
        simp
      · by_cases hk1 : k.val = 1
        · have hk1e : k = ⟨1, by omega⟩ := Fin.ext hk1
          rw [hk1e, h10]
          simp
        · simp only [hk0, hk1, ↓reduceDIte]
          apply Fin.ext
          dsimp only [h]
          have hke : (⟨k.val - 2 + 2, by omega⟩ : Fin (2 * (m + 1))) = k :=
            Fin.ext (by dsimp only; omega)
          have hgt := hgt0 ⟨k.val - 2, by omega⟩
          rw [hke] at hgt ⊢
          omega
  · let S0 := Finset.univ.filter fun h : Fin (2 * m) → Fin c => oddFubiniValidWeak h
    have hprod : (c + 1) * S0.card = ((Finset.univ : Finset (Fin (c + 1))) ×ˢ S0).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    symm
    let gap : Fin (c + 1) → Fin c → Fin (c + 2) := fun u y =>
      if y.val < u.val then ⟨y.val + 1, by omega⟩ else ⟨y.val + 2, by omega⟩
    have hgap_lt : ∀ (u : Fin (c + 1)) (y1 y2 : Fin c), y1 < y2 → gap u y1 < gap u y2 := by
      intro u y1 y2 hlt
      have hv := Fin.lt_def.mp hlt
      rw [Fin.lt_def]
      dsimp only [gap]
      split_ifs <;> dsimp only <;> omega
    have hgap_le : ∀ (u : Fin (c + 1)) (y1 y2 : Fin c), y1 ≤ y2 → gap u y1 ≤ gap u y2 := by
      intro u y1 y2 hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_of_lt (hgap_lt u y1 y2 hlt)
      · exact le_rfl
    have hgap_inj : ∀ u : Fin (c + 1), Function.Injective (gap u) := by
      intro u y1 y2 heq
      rcases lt_trichotomy y1 y2 with h | h | h
      · exact (ne_of_lt (hgap_lt u y1 y2 h) heq).elim
      · exact h
      · exact (ne_of_gt (hgap_lt u y2 y1 h) heq).elim
    have hgap_pos : ∀ (u : Fin (c + 1)) (y : Fin c), 0 < (gap u y).val := by
      intro u y
      dsimp only [gap]
      split_ifs <;> dsimp only <;> omega
    have hgap_ne : ∀ (u : Fin (c + 1)) (y : Fin c), gap u y ≠ ⟨u.val + 1, by omega⟩ := by
      intro u y heq
      have hv := congrArg Fin.val heq
      dsimp only [gap] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
    apply Finset.card_bij
      (fun (uh : Fin (c + 1) × (Fin (2 * m) → Fin c)) _ =>
        fun k : Fin (2 * (m + 1)) =>
          if h0 : k.val = 0 then ⟨uh.1.val + 1, by omega⟩
          else if h1 : k.val = 1 then ⟨0, by omega⟩
          else gap uh.1 (uh.2 ⟨k.val - 2, by omega⟩))
    · rintro ⟨u, h⟩ huh
      have hh : oddFubiniValidWeak h := (Finset.mem_filter.mp (Finset.mem_product.mp huh).2).2
      rcases hh with ⟨hsurj, hstep, hodd⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · intro y
        by_cases hy0 : y.val = 0
        · exact ⟨⟨1, by omega⟩, Fin.ext (by dsimp only; simp [hy0])⟩
        · by_cases hyu : y.val = u.val + 1
          · exact ⟨⟨0, by omega⟩, Fin.ext (by dsimp only; simp [hyu])⟩
          · by_cases hylt : y.val < u.val + 1
            · rcases hsurj ⟨y.val - 1, by omega⟩ with ⟨i, hi⟩
              refine ⟨⟨i.val + 2, by omega⟩, Fin.ext ?_⟩
              dsimp only
              have hn0 : ¬ (i.val + 2 = 0) := by omega
              have hn1 : ¬ (i.val + 2 = 1) := by omega
              simp only [hn0, hn1, ↓reduceDIte]
              have heq : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
              rw [heq, hi]
              dsimp only [gap]
              split_ifs <;> dsimp only <;> omega
            · rcases hsurj ⟨y.val - 2, by omega⟩ with ⟨i, hi⟩
              refine ⟨⟨i.val + 2, by omega⟩, Fin.ext ?_⟩
              dsimp only
              have hn0 : ¬ (i.val + 2 = 0) := by omega
              have hn1 : ¬ (i.val + 2 = 1) := by omega
              simp only [hn0, hn1, ↓reduceDIte]
              have heq : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
              rw [heq, hi]
              dsimp only [gap]
              split_ifs <;> dsimp only <;> omega
      · intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          dsimp only
          simp only [Nat.mul_zero, zero_add, one_ne_zero, ↓reduceDIte, Nat.add_eq_zero_iff,
            and_false, Fin.lt_def]
          exact hgap_pos u _
        · dsimp only
          have hn1 : ¬ (2 * t + 1 = 0) := by omega
          have hn2 : ¬ (2 * t + 1 = 1) := by omega
          have hn3 : ¬ (2 * (t + 1) + 1 = 0) := by omega
          have hn4 : ¬ (2 * (t + 1) + 1 = 1) := by omega
          simp only [hn1, hn2, hn3, hn4, ↓reduceDIte]
          apply hgap_lt
          have hst := hstep (t - 1) (by omega)
          have he1 : (⟨2 * t + 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (t - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * (t + 1) + 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * ((t - 1) + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [he1, he2]
          exact hst
      · intro t
        by_cases ht0 : t.val = 0
        · dsimp only
          simp [ht0]
        · dsimp only
          have hn1 : ¬ (2 * t.val + 1 = 0) := by omega
          have hn2 : ¬ (2 * t.val + 1 = 1) := by omega
          have hn3 : ¬ (2 * t.val = 0) := by omega
          have hn4 : ¬ (2 * t.val = 1) := by omega
          simp only [hn1, hn2, hn3, hn4, ↓reduceDIte]
          apply hgap_le
          have hod := hodd ⟨t.val - 1, by omega⟩
          have he1 : (⟨2 * t.val + 1 - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (t.val - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * t.val - 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (t.val - 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [he1, he2]
          exact hod
      · dsimp only [P]
        simp only [↓reduceDIte]
        push Not
        refine ⟨?_, ?_⟩
        · intro heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        · intro i
          have hn0 : ¬ (i.val + 2 = 0) := by omega
          have hn1 : ¬ (i.val + 2 = 1) := by omega
          simp only [hn0, hn1, ↓reduceDIte]
          exact hgap_ne u _
    · rintro ⟨u1, h1⟩ _ ⟨u2, h2⟩ _ hEq
      have hu : u1 = u2 := by
        have := congrFun hEq ⟨0, by omega⟩
        simp only [↓reduceDIte] at this
        have hv := congrArg Fin.val this
        dsimp only at hv
        exact Fin.ext (by omega)
      subst hu
      have hh : h1 = h2 := by
        funext i
        have := congrFun hEq ⟨i.val + 2, by omega⟩
        have hn0 : ¬ (i.val + 2 = 0) := by omega
        have hn1 : ¬ (i.val + 2 = 1) := by omega
        simp only [hn0, hn1, ↓reduceDIte] at this
        have heq : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
        rw [heq] at this
        exact hgap_inj u1 this
      exact Prod.ext rfl hh
    · intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hgS, hgNP⟩
      have hgV : oddFubiniValidWeak g := (Finset.mem_filter.mp hgS).2
      have ⟨h10, hgt0⟩ := oddFubini_validWeak_min g hgV
      rcases hgV with ⟨hsurj, hstep, hodd⟩
      dsimp only [P] at hgNP
      push Not at hgNP
      rcases hgNP with ⟨hg0ne, hgno⟩
      have hg0pos : 0 < (g ⟨0, by omega⟩).val := by
        by_contra h0
        exact hg0ne (Fin.ext (by dsimp only; omega))
      let u : Fin (c + 1) := ⟨(g ⟨0, by omega⟩).val - 1, by omega⟩
      let h : Fin (2 * m) → Fin c := fun i =>
        if hlt : (g ⟨i.val + 2, by omega⟩).val < (g ⟨0, by omega⟩).val then
          ⟨(g ⟨i.val + 2, by omega⟩).val - 1, by
            have := hgt0 i; omega⟩
        else
          ⟨(g ⟨i.val + 2, by omega⟩).val - 2, by
            have := hgt0 i
            have hne : (g ⟨i.val + 2, by omega⟩).val ≠ (g ⟨0, by omega⟩).val := fun hv => hgno i (Fin.ext hv)
            omega⟩
      have hgap_h : ∀ i : Fin (2 * m), gap u (h i) = g ⟨i.val + 2, by omega⟩ := by
        intro i
        have hpos := hgt0 i
        have hne : (g ⟨i.val + 2, by omega⟩).val ≠ (g ⟨0, by omega⟩).val := fun hv =>
          hgno i (Fin.ext hv)
        apply Fin.ext
        dsimp only [gap, h, u]
        split_ifs at * <;> dsimp only at * <;> omega
      have hhV : oddFubiniValidWeak h := by
        refine ⟨?_, ?_, ?_⟩
        · intro y
          rcases hsurj (gap u y) with ⟨k, hk⟩
          have hk0 : k.val ≠ 0 := by
            intro h0
            have hk0e : k = ⟨0, by omega⟩ := Fin.ext h0
            rw [hk0e] at hk
            exact hgap_ne u y (by
              rw [← hk]
              exact Fin.ext (by dsimp only [u]; omega))
          have hk1 : k.val ≠ 1 := by
            intro h1
            have hk1e : k = ⟨1, by omega⟩ := Fin.ext h1
            rw [hk1e, h10] at hk
            have := hgap_pos u y
            rw [← hk] at this
            dsimp only at this
            omega
          refine ⟨⟨k.val - 2, by omega⟩, ?_⟩
          apply hgap_inj u
          rw [hgap_h]
          have hke : (⟨k.val - 2 + 2, by omega⟩ : Fin (2 * (m + 1))) = k :=
            Fin.ext (by dsimp only; omega)
          rw [hke, hk]
        · intro t ht
          have hst := hstep (t + 1) (by omega)
          have he1 : (⟨2 * t + 1 + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (t + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * (t + 1) + 1 + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * ((t + 1) + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hglt : gap u (h ⟨2 * t + 1, by omega⟩) < gap u (h ⟨2 * (t + 1) + 1, by omega⟩) := by
            rw [hgap_h, hgap_h, he1, he2]
            exact hst
          rcases lt_trichotomy (h ⟨2 * t + 1, by omega⟩) (h ⟨2 * (t + 1) + 1, by omega⟩) with hlt | heq | hgt
          · exact hlt
          · rw [heq] at hglt; exact (lt_irrefl _ hglt).elim
          · exact (lt_asymm hglt (hgap_lt u _ _ hgt)).elim
        · intro t
          have hod := hodd ⟨t.val + 1, by omega⟩
          have he1 : (⟨2 * t.val + 1 + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (t.val + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have he2 : (⟨2 * t.val + 2, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * (t.val + 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hgle : gap u (h ⟨2 * t.val + 1, by omega⟩) ≤ gap u (h ⟨2 * t.val, by omega⟩) := by
            rw [hgap_h, hgap_h, he1, he2]
            exact hod
          by_contra hnotle
          have hgt : h ⟨2 * t.val, by omega⟩ < h ⟨2 * t.val + 1, by omega⟩ := lt_of_not_ge hnotle
          exact not_lt_of_ge hgle (hgap_lt u _ _ hgt)
      refine ⟨(u, h), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhV⟩⟩, ?_⟩
      funext k
      by_cases hk0 : k.val = 0
      · have hk0e : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk0e]
        simp only [↓reduceDIte]
        exact Fin.ext (by dsimp only [u]; omega)
      · by_cases hk1 : k.val = 1
        · have hk1e : k = ⟨1, by omega⟩ := Fin.ext hk1
          rw [hk1e, h10]
          simp
        · simp only [hk0, hk1, ↓reduceDIte]
          rw [hgap_h]
          have hke : (⟨k.val - 2 + 2, by omega⟩ : Fin (2 * (m + 1))) = k :=
            Fin.ext (by dsimp only; omega)
          rw [hke]


private lemma oddFubiniSecondOrderEulerian_one_one :
    oddFubiniSecondOrderEulerian 1 1 = 1 := by
  classical
  unfold oddFubiniSecondOrderEulerian
  have heq : (Finset.univ.filter fun word : Fin (2 * 1) → Fin 1 =>
      oddFubiniIsStirlingWord word ∧ oddFubiniStirlingDescents word = 1) =
      {fun _ => ⟨0, by omega⟩} := by
    ext word
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      funext i
      exact Subsingleton.elim _ _
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a
        have ha : a = ⟨0, by omega⟩ := Subsingleton.elim _ _
        subst ha
        simp
      · intro i p q hip hpq _
        have : i.val < p.val := Fin.lt_def.mp hip
        have : p.val < q.val := Fin.lt_def.mp hpq
        omega
      · unfold oddFubiniStirlingDescents
        simp only [one_ne_zero, ↓reduceIte]
        have hempty : (Finset.univ.filter fun i : Fin (2 * 1) =>
            ∃ p : Fin (2 * 1), i.val + 1 = p.val ∧ (⟨0, by omega⟩ : Fin 1) < ⟨0, by omega⟩) = ∅ := by
          ext i
          simp
        rw [hempty, Finset.card_empty]
  rw [heq, Finset.card_singleton]

private lemma oddFubiniSecondOrderEulerian_one_ne {d : ℕ} (hd : d ≠ 1) :
    oddFubiniSecondOrderEulerian 1 d = 0 := by
  classical
  unfold oddFubiniSecondOrderEulerian
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro word _ ⟨_, hdesc⟩
  apply hd
  rw [← hdesc]
  unfold oddFubiniStirlingDescents
  simp only [one_ne_zero, ↓reduceIte]
  have hempty : (Finset.univ.filter fun i : Fin (2 * 1) =>
      ∃ p : Fin (2 * 1), i.val + 1 = p.val ∧ word p < word i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
    intro p ⟨_, hlt⟩
    have : word p = word i := Subsingleton.elim _ _
    rw [this] at hlt
    exact lt_irrefl _ hlt
  rw [hempty, Finset.card_empty]

private lemma oddFubiniSecondOrderEulerian_zero {m : ℕ} (hm : 1 ≤ m) :
    oddFubiniSecondOrderEulerian m 0 = 0 := by
  classical
  unfold oddFubiniSecondOrderEulerian
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro word _ ⟨_, hdesc⟩
  unfold oddFubiniStirlingDescents at hdesc
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte] at hdesc
  omega

private def oddFubiniInsertPair {m : ℕ} (pos : Fin (2 * m + 1)) (u : Fin (2 * m) → Fin m) :
    Fin (2 * (m + 1)) → Fin (m + 1) := fun k =>
  if h1 : k.val < pos.val then (u ⟨k.val, by omega⟩).castSucc
  else if h2 : k.val < pos.val + 2 then Fin.last m
  else (u ⟨k.val - 2, by omega⟩).castSucc

private def oddFubiniIsDescPos {m : ℕ} (u : Fin (2 * m) → Fin m) (pos : Fin (2 * m + 1)) : Prop :=
  pos.val = 2 * m ∨ ∃ p q : Fin (2 * m), p.val + 1 = q.val ∧ q.val = pos.val ∧ u q < u p

private lemma oddFubini_card_descPos {m : ℕ} (hm : 1 ≤ m) (u : Fin (2 * m) → Fin m) :
    (by classical exact (Finset.univ.filter (oddFubiniIsDescPos u)).card) =
      oddFubiniStirlingDescents u := by
  classical
  unfold oddFubiniStirlingDescents
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  let S := Finset.univ.filter (oddFubiniIsDescPos u)
  let lastPos : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
  have hlast : lastPos ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  rw [← Finset.card_erase_add_one hlast, add_comm]
  congr 1
  apply Finset.card_bij
    (fun (pos : Fin (2 * m + 1)) (hpos : pos ∈ S.erase lastPos) =>
      (⟨pos.val - 1, by
        have hne : pos ≠ lastPos := (Finset.mem_erase.mp hpos).1
        have hlt : pos.val < 2 * m := by
          have : pos.val ≠ 2 * m := fun hv => hne (Fin.ext hv)
          omega
        omega⟩ : Fin (2 * m)))
  · intro pos hpos
    rcases Finset.mem_erase.mp hpos with ⟨hne, hmem⟩
    have hdp := (Finset.mem_filter.mp hmem).2
    have hne2m : pos.val ≠ 2 * m := fun hv => hne (Fin.ext hv)
    rcases hdp with h2m | ⟨p, q, hpq, hqp, hlt⟩
    · exact (hne2m h2m).elim
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, q, by dsimp only; omega, ?_⟩
      have hpeq : (⟨pos.val - 1, by omega⟩ : Fin (2 * m)) = p := Fin.ext (by dsimp only; omega)
      rw [hpeq]
      exact hlt
  · intro pos1 hpos1 pos2 hpos2 hEq
    rcases Finset.mem_erase.mp hpos1 with ⟨hne1, hmem1⟩
    rcases Finset.mem_erase.mp hpos2 with ⟨hne2, hmem2⟩
    have hdp1 := (Finset.mem_filter.mp hmem1).2
    have hdp2 := (Finset.mem_filter.mp hmem2).2
    have hpos1_gt : 0 < pos1.val := by
      rcases hdp1 with h2m | ⟨p, q, hpq, hqp, _⟩
      · exact (hne1 (Fin.ext h2m)).elim
      · omega
    have hpos2_gt : 0 < pos2.val := by
      rcases hdp2 with h2m | ⟨p, q, hpq, hqp, _⟩
      · exact (hne2 (Fin.ext h2m)).elim
      · omega
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨q, hpq, hlt⟩
    let pos : Fin (2 * m + 1) := ⟨q.val, by omega⟩
    have hmem : pos ∈ S.erase lastPos := by
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨?_, Finset.mem_univ _, Or.inr ⟨p, q, hpq, rfl, hlt⟩⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp only [pos, lastPos] at this
      omega
    refine ⟨pos, hmem, Fin.ext (by dsimp only [pos]; omega)⟩

private lemma oddFubini_descents_insertPair {m : ℕ} (hm : 1 ≤ m)
    (pos : Fin (2 * m + 1)) (u : Fin (2 * m) → Fin m)
    [Decidable (oddFubiniIsDescPos u pos)] :
    oddFubiniStirlingDescents (oddFubiniInsertPair pos u) =
      if oddFubiniIsDescPos u pos then oddFubiniStirlingDescents u
      else oddFubiniStirlingDescents u + 1 := by
  classical
  let w := oddFubiniInsertPair pos u
  unfold oddFubiniStirlingDescents
  have hm0 : m ≠ 0 := by omega
  have hm1 : m + 1 ≠ 0 := by omega
  simp only [hm0, hm1, ↓reduceIte]
  let Du := Finset.univ.filter fun i : Fin (2 * m) =>
    ∃ p : Fin (2 * m), i.val + 1 = p.val ∧ u p < u i
  let Dw := Finset.univ.filter fun k : Fin (2 * (m + 1)) =>
    ∃ q : Fin (2 * (m + 1)), k.val + 1 = q.val ∧ w q < w k
  have hw_lt_pos : ∀ k : Fin (2 * (m + 1)), (hk : k.val < pos.val) →
      w k = (u ⟨k.val, by omega⟩).castSucc := by
    intro k hk; dsimp only [w, oddFubiniInsertPair]; simp [hk]
  have hw_eq_pos : ∀ k : Fin (2 * (m + 1)), k.val = pos.val ∨ k.val = pos.val + 1 →
      w k = Fin.last m := by
    intro k hk
    dsimp only [w, oddFubiniInsertPair]
    have hn1 : ¬ k.val < pos.val := by omega
    have h2 : k.val < pos.val + 2 := by omega
    simp [hn1, h2]
  have hw_gt_pos : ∀ k : Fin (2 * (m + 1)), (hk : pos.val + 2 ≤ k.val) →
      w k = (u ⟨k.val - 2, by omega⟩).castSucc := by
    intro k hk
    dsimp only [w, oddFubiniInsertPair]
    have hn1 : ¬ k.val < pos.val := by omega
    have hn2 : ¬ k.val < pos.val + 2 := by omega
    simp [hn1, hn2]
  have hcast_lt_last : ∀ a : Fin m, a.castSucc < Fin.last m := fun a =>
    Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])
  by_cases hpos2m : pos.val = 2 * m
  · have hdp : oddFubiniIsDescPos u pos := Or.inl hpos2m
    simp only [hdp, ↓reduceIte]
    congr 1
    apply Finset.card_bij
      (fun (k : Fin (2 * (m + 1))) (hk : k ∈ Dw) =>
        (⟨k.val, by
          rcases (Finset.mem_filter.mp hk).2 with ⟨q, hkq, hlt⟩
          by_contra hge
          have hk_cases : k.val = 2 * m - 1 ∨ k.val = 2 * m ∨ k.val = 2 * m + 1 := by omega
          rcases hk_cases with h1 | h2 | h3
          · have hwk : w k = (u ⟨k.val, by omega⟩).castSucc := hw_lt_pos k (by omega)
            have hwq : w q = Fin.last m := hw_eq_pos q (by omega)
            rw [hwk, hwq] at hlt
            exact not_lt_of_gt (hcast_lt_last _) hlt
          · have hwk : w k = Fin.last m := hw_eq_pos k (by omega)
            have hwq : w q = Fin.last m := hw_eq_pos q (by omega)
            rw [hwk, hwq] at hlt
            exact lt_irrefl _ hlt
          · omega⟩ : Fin (2 * m)))
    · intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨q, hkq, hlt⟩
      have hkq_lt : q.val < 2 * m := by
        by_contra hge
        have hq_cases : q.val = 2 * m ∨ q.val = 2 * m + 1 := by omega
        rcases hq_cases with h1 | h2
        · have hwk : w k = (u ⟨k.val, by omega⟩).castSucc := hw_lt_pos k (by omega)
          have hwq : w q = Fin.last m := hw_eq_pos q (by omega)
          rw [hwk, hwq] at hlt
          exact not_lt_of_gt (hcast_lt_last _) hlt
        · have hwk : w k = Fin.last m := hw_eq_pos k (by omega)
          have hwq : w q = Fin.last m := hw_eq_pos q (by omega)
          rw [hwk, hwq] at hlt
          exact lt_irrefl _ hlt
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨q.val, hkq_lt⟩, by dsimp only; omega, ?_⟩
      have hwk : w k = (u ⟨k.val, by omega⟩).castSucc := hw_lt_pos k (by omega)
      have hwq : w q = (u ⟨q.val, by omega⟩).castSucc := hw_lt_pos q (by omega)
      rw [hwk, hwq] at hlt
      exact Fin.castSucc_lt_castSucc_iff.mp hlt
    · intro k1 _ k2 _ hEq
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      exact Fin.ext hv
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨p, hip, hlt⟩
      refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨p.val, by omega⟩, by dsimp only; omega, ?_⟩
      rw [hw_lt_pos ⟨i.val, by omega⟩ (by dsimp only; omega),
          hw_lt_pos ⟨p.val, by omega⟩ (by dsimp only; omega)]
      exact Fin.castSucc_lt_castSucc_iff.mpr hlt
  · have hpos_lt : pos.val < 2 * m := by omega
    let newDesc : Fin (2 * (m + 1)) := ⟨pos.val + 1, by omega⟩
    have hnew_mem : newDesc ∈ Dw := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨pos.val + 2, by omega⟩, rfl, ?_⟩
      rw [hw_eq_pos newDesc (Or.inr rfl), hw_gt_pos ⟨pos.val + 2, by omega⟩ (by dsimp only; omega)]
      exact hcast_lt_last _
    have hcard_split : Dw.card = (Dw.erase newDesc).card + 1 := (Finset.card_erase_add_one hnew_mem).symm
    let Du' := Du.filter (fun i : Fin (2 * m) => i.val + 1 ≠ pos.val)
    have hbij_erase : (Dw.erase newDesc).card = Du'.card := by
      apply Finset.card_bij
        (fun (k : Fin (2 * (m + 1))) (hk : k ∈ Dw.erase newDesc) =>
          if hlt : k.val < pos.val then (⟨k.val, by omega⟩ : Fin (2 * m))
          else (⟨k.val - 2, by
            rcases Finset.mem_erase.mp hk with ⟨hne, hmem⟩
            have hne1 : k.val ≠ pos.val + 1 := fun hv => hne (Fin.ext hv)
            have hne0 : k.val ≠ pos.val := by
              intro hv
              rcases (Finset.mem_filter.mp hmem).2 with ⟨q, hkq, hltw⟩
              rw [hw_eq_pos k (Or.inl hv), hw_eq_pos q (Or.inr (by omega))] at hltw
              exact lt_irrefl _ hltw
            omega⟩ : Fin (2 * m)))
      · intro k hk
        rcases Finset.mem_erase.mp hk with ⟨hne, hmem⟩
        rcases (Finset.mem_filter.mp hmem).2 with ⟨q, hkq, hltw⟩
        have hne1 : k.val ≠ pos.val + 1 := fun hv => hne (Fin.ext hv)
        have hne0 : k.val ≠ pos.val := by
          intro hv
          rw [hw_eq_pos k (Or.inl hv), hw_eq_pos q (Or.inr (by omega))] at hltw
          exact lt_irrefl _ hltw
        have hne_prev : k.val + 1 ≠ pos.val := by
          intro hv
          rw [hw_lt_pos k (by omega), hw_eq_pos q (Or.inl (by omega))] at hltw
          exact not_lt_of_gt (hcast_lt_last _) hltw
        by_cases hklt : k.val < pos.val
        · simp only [hklt, ↓reduceDIte]
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ⟨q.val, by omega⟩, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
          rw [hw_lt_pos k hklt, hw_lt_pos q (by omega)] at hltw
          exact Fin.castSucc_lt_castSucc_iff.mp hltw
        · simp only [hklt, ↓reduceDIte]
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ⟨q.val - 2, by omega⟩, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
          rw [hw_gt_pos k (by omega), hw_gt_pos q (by omega)] at hltw
          exact Fin.castSucc_lt_castSucc_iff.mp hltw
      · intro k1 hk1 k2 hk2 hEq
        rcases Finset.mem_erase.mp hk1 with ⟨hne1, hmem1⟩
        rcases Finset.mem_erase.mp hk2 with ⟨hne2, hmem2⟩
        have h1ne1 : k1.val ≠ pos.val + 1 := fun hv => hne1 (Fin.ext hv)
        have h2ne1 : k2.val ≠ pos.val + 1 := fun hv => hne2 (Fin.ext hv)
        have h1ne0 : k1.val ≠ pos.val := by
          intro hv
          rcases (Finset.mem_filter.mp hmem1).2 with ⟨q, hkq, hltw⟩
          rw [hw_eq_pos k1 (Or.inl hv), hw_eq_pos q (Or.inr (by omega))] at hltw
          exact lt_irrefl _ hltw
        have h2ne0 : k2.val ≠ pos.val := by
          intro hv
          rcases (Finset.mem_filter.mp hmem2).2 with ⟨q, hkq, hltw⟩
          rw [hw_eq_pos k2 (Or.inl hv), hw_eq_pos q (Or.inr (by omega))] at hltw
          exact lt_irrefl _ hltw
        have hv := congrArg Fin.val hEq
        by_cases h1 : k1.val < pos.val <;> by_cases h2 : k2.val < pos.val
        · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
        · simp only [h1, h2, ↓reduceDIte] at hv; omega
        · simp only [h1, h2, ↓reduceDIte] at hv; omega
        · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiDu, hine⟩
        rcases (Finset.mem_filter.mp hiDu).2 with ⟨p, hip, hlt⟩
        by_cases hilt : i.val < pos.val
        · have hmem : (⟨i.val, by omega⟩ : Fin (2 * (m + 1))) ∈ Dw.erase newDesc := by
            rw [Finset.mem_erase, Finset.mem_filter]
            refine ⟨fun heq => by have := congrArg Fin.val heq; dsimp only [newDesc] at this; omega,
              Finset.mem_univ _, ⟨p.val, by omega⟩, by dsimp only; omega, ?_⟩
            rw [hw_lt_pos ⟨i.val, by omega⟩ (by dsimp only; omega),
                hw_lt_pos ⟨p.val, by omega⟩ (by dsimp only; omega)]
            exact Fin.castSucc_lt_castSucc_iff.mpr hlt
          refine ⟨⟨i.val, by omega⟩, hmem, ?_⟩
          simp only [hilt, ↓reduceDIte]
        · have hmem : (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 1))) ∈ Dw.erase newDesc := by
            rw [Finset.mem_erase, Finset.mem_filter]
            refine ⟨fun heq => by have := congrArg Fin.val heq; dsimp only [newDesc] at this; omega,
              Finset.mem_univ _, ⟨p.val + 2, by omega⟩, by dsimp only; omega, ?_⟩
            rw [hw_gt_pos ⟨i.val + 2, by omega⟩ (by dsimp only; omega),
                hw_gt_pos ⟨p.val + 2, by omega⟩ (by dsimp only; omega)]
            have he1 : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
            have he2 : (⟨p.val + 2 - 2, by omega⟩ : Fin (2 * m)) = p := Fin.ext (by dsimp only; omega)
            rw [he1, he2]
            exact Fin.castSucc_lt_castSucc_iff.mpr hlt
          refine ⟨⟨i.val + 2, by omega⟩, hmem, ?_⟩
          have hn : ¬ (i.val + 2 < pos.val) := by omega
          simp only [hn, ↓reduceDIte]
          exact Fin.ext (by dsimp only; omega)
    by_cases hdp : oddFubiniIsDescPos u pos
    · simp only [hdp, ↓reduceIte]
      rcases hdp with h2m | ⟨p, q, hpq, hqp, hlt⟩
      · exact (hpos2m h2m).elim
      · have hpDu : p ∈ Du := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hpq, hlt⟩
        have hDu' : Du' = Du.erase p := by
          ext i
          simp only [Du', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hi, hine⟩
            exact ⟨fun heq => hine (by rw [heq, hpq, hqp]), hi⟩
          · rintro ⟨hne, hi⟩
            exact ⟨hi, fun heq => hne (Fin.ext (by omega))⟩
        rw [hcard_split, hbij_erase, hDu', Finset.card_erase_add_one hpDu]
    · simp only [hdp, ↓reduceIte]
      have hDu' : Du' = Du := by
        ext i
        simp only [Du', Finset.mem_filter, and_iff_left_iff_imp]
        intro hi heq
        rcases (Finset.mem_filter.mp hi).2 with ⟨p, hip, hlt⟩
        exact hdp (Or.inr ⟨i, p, hip, by omega, hlt⟩)
      change 1 + Dw.card = 1 + Du.card + 1
      rw [hcard_split, hbij_erase, hDu']
      omega

private lemma oddFubini_isStirlingWord_insertPair {m : ℕ}
    (pos : Fin (2 * m + 1)) (u : Fin (2 * m) → Fin m)
    (hu : oddFubiniIsStirlingWord u) :
    oddFubiniIsStirlingWord (oddFubiniInsertPair pos u) := by
  classical
  let w := oddFubiniInsertPair pos u
  rcases hu with ⟨hcnt, hbetw⟩
  have hw_lt : ∀ k : Fin (2 * (m + 1)), (hk : k.val < pos.val) →
      w k = (u ⟨k.val, by omega⟩).castSucc := by
    intro k hk; dsimp only [w, oddFubiniInsertPair]; simp [hk]
  have hw_mid : ∀ k : Fin (2 * (m + 1)), k.val = pos.val ∨ k.val = pos.val + 1 →
      w k = Fin.last m := by
    intro k hk; dsimp only [w, oddFubiniInsertPair]
    have h1 : ¬ k.val < pos.val := by omega
    have h2 : k.val < pos.val + 2 := by omega
    simp [h1, h2]
  have hw_gt : ∀ k : Fin (2 * (m + 1)), (hk : pos.val + 2 ≤ k.val) →
      w k = (u ⟨k.val - 2, by omega⟩).castSucc := by
    intro k hk; dsimp only [w, oddFubiniInsertPair]
    have h1 : ¬ k.val < pos.val := by omega
    have h2 : ¬ k.val < pos.val + 2 := by omega
    simp [h1, h2]
  constructor
  · intro a
    by_cases ha : a = Fin.last m
    · subst ha
      have hfilt : (Finset.univ.filter fun k : Fin (2 * (m + 1)) => w k = Fin.last m) =
          {⟨pos.val, by omega⟩, ⟨pos.val + 1, by omega⟩} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hwk
          by_cases h1 : k.val < pos.val
          · rw [hw_lt k h1] at hwk
            exact (ne_of_lt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hwk).elim
          · by_cases h2 : k.val < pos.val + 2
            · have : k.val = pos.val ∨ k.val = pos.val + 1 := by omega
              rcases this with hv | hv
              · left; exact Fin.ext hv
              · right; exact Fin.ext hv
            · rw [hw_gt k (by omega)] at hwk
              exact (ne_of_lt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hwk).elim
        · rintro (rfl | rfl)
          · exact hw_mid _ (Or.inl rfl)
          · exact hw_mid _ (Or.inr rfl)
      rw [hfilt, Finset.card_pair]
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    · let a' : Fin m := ⟨a.val, by
        have : a.val ≠ m := fun hv => ha (Fin.ext hv)
        omega⟩
      have ha_eq : a = a'.castSucc := Fin.ext rfl
      have hfilt_eq : (Finset.univ.filter fun k : Fin (2 * (m + 1)) => w k = a).card =
          (Finset.univ.filter fun k : Fin (2 * (m + 1)) => w k = a'.castSucc).card := by
        rw [ha_eq]
      change (Finset.univ.filter fun k : Fin (2 * (m + 1)) => w k = a).card = 2
      rw [hfilt_eq]
      trans (Finset.univ.filter fun i : Fin (2 * m) => u i = a').card
      swap
      · exact hcnt a'
      apply Finset.card_bij
        (fun (k : Fin (2 * (m + 1))) (hk : k ∈ Finset.univ.filter fun k => w k = a'.castSucc) =>
          if h1 : k.val < pos.val then (⟨k.val, by omega⟩ : Fin (2 * m))
          else (⟨k.val - 2, by
            have hwk : w k = a'.castSucc := (Finset.mem_filter.mp hk).2
            have hn2 : ¬ k.val < pos.val + 2 := by
              intro h2
              rw [hw_mid k (by omega)] at hwk
              exact (ne_of_gt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hwk).elim
            omega⟩ : Fin (2 * m)))
      · intro k hk
        have hwk : w k = a'.castSucc := (Finset.mem_filter.mp hk).2
        by_cases h1 : k.val < pos.val
        · simp only [h1, ↓reduceDIte]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hw_lt k h1] at hwk
          exact Fin.castSucc_inj.mp hwk
        · simp only [h1, ↓reduceDIte]
          have hn2 : ¬ k.val < pos.val + 2 := by
            intro h2
            rw [hw_mid k (by omega)] at hwk
            exact (ne_of_gt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hwk).elim
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hw_gt k (by omega)] at hwk
          exact Fin.castSucc_inj.mp hwk
      · intro k1 hk1 k2 hk2 hEq
        have hwk1 : w k1 = a'.castSucc := (Finset.mem_filter.mp hk1).2
        have hwk2 : w k2 = a'.castSucc := (Finset.mem_filter.mp hk2).2
        have hv := congrArg Fin.val hEq
        by_cases h1 : k1.val < pos.val <;> by_cases h2 : k2.val < pos.val
        · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
        · have hn2 : ¬ k2.val < pos.val + 2 := by
            intro h2'
            rw [hw_mid k2 (by omega)] at hwk2
            exact (ne_of_gt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hwk2).elim
          simp only [h1, h2, ↓reduceDIte] at hv; omega
        · have hn1 : ¬ k1.val < pos.val + 2 := by
            intro h1'
            rw [hw_mid k1 (by omega)] at hwk1
            exact (ne_of_gt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hwk1).elim
          simp only [h1, h2, ↓reduceDIte] at hv; omega
        · have hn1 : ¬ k1.val < pos.val + 2 := by
            intro h1'
            rw [hw_mid k1 (by omega)] at hwk1
            exact (ne_of_gt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hwk1).elim
          have hn2 : ¬ k2.val < pos.val + 2 := by
            intro h2'
            rw [hw_mid k2 (by omega)] at hwk2
            exact (ne_of_gt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hwk2).elim
          simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      · intro i hi
        have hui : u i = a' := (Finset.mem_filter.mp hi).2
        by_cases h1 : i.val < pos.val
        · refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hw_lt ⟨i.val, by omega⟩ (by dsimp only; omega), hui]
          · simp only [h1, ↓reduceDIte]
        · refine ⟨⟨i.val + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hw_gt ⟨i.val + 2, by omega⟩ (by dsimp only; omega)]
            have heq : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
            rw [heq, hui]
          · have hn : ¬ (i.val + 2 < pos.val) := by omega
            simp only [hn, ↓reduceDIte]
            exact Fin.ext (by dsimp only; omega)
  · intro i p q hip hpq hiq
    change w i = w q at hiq
    change w i < w p
    have hipv : i.val < p.val := Fin.lt_def.mp hip
    have hpqv : p.val < q.val := Fin.lt_def.mp hpq
    by_cases hi1 : i.val < pos.val
    · rw [hw_lt i hi1] at hiq ⊢
      by_cases hp1 : p.val < pos.val
      · rw [hw_lt p hp1]
        by_cases hq1 : q.val < pos.val
        · rw [hw_lt q hq1] at hiq
          exact Fin.castSucc_lt_castSucc_iff.mpr
            (hbetw ⟨i.val, by omega⟩ ⟨p.val, by omega⟩ ⟨q.val, by omega⟩
              (Fin.lt_def.mpr hipv) (Fin.lt_def.mpr hpqv) (Fin.castSucc_inj.mp hiq))
        · by_cases hq2 : q.val < pos.val + 2
          · rw [hw_mid q (by omega)] at hiq
            exact (ne_of_lt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hiq).elim
          · rw [hw_gt q (by omega)] at hiq
            exact Fin.castSucc_lt_castSucc_iff.mpr
              (hbetw ⟨i.val, by omega⟩ ⟨p.val, by omega⟩ ⟨q.val - 2, by omega⟩
                (Fin.lt_def.mpr hipv) (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.castSucc_inj.mp hiq))
      · by_cases hp2 : p.val < pos.val + 2
        · rw [hw_mid p (by omega)]
          exact Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])
        · rw [hw_gt p (by omega)]
          rw [hw_gt q (by omega)] at hiq
          exact Fin.castSucc_lt_castSucc_iff.mpr
            (hbetw ⟨i.val, by omega⟩ ⟨p.val - 2, by omega⟩ ⟨q.val - 2, by omega⟩
              (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr (by dsimp only; omega))
              (Fin.castSucc_inj.mp hiq))
    · by_cases hi2 : i.val < pos.val + 2
      · rw [hw_mid i (by omega)] at hiq
        have hq2 : pos.val + 2 ≤ q.val := by omega
        rw [hw_gt q hq2] at hiq
        exact (ne_of_gt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) hiq).elim
      · rw [hw_gt i (by omega)] at hiq ⊢
        rw [hw_gt p (by omega)]
        rw [hw_gt q (by omega)] at hiq
        exact Fin.castSucc_lt_castSucc_iff.mpr
          (hbetw ⟨i.val - 2, by omega⟩ ⟨p.val - 2, by omega⟩ ⟨q.val - 2, by omega⟩
            (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr (by dsimp only; omega))
            (Fin.castSucc_inj.mp hiq))

private lemma oddFubini_stirling_last_adj {m : ℕ} (w : Fin (2 * (m + 1)) → Fin (m + 1))
    (hw : oddFubiniIsStirlingWord w) :
    ∃ pos : Fin (2 * m + 1),
      (∀ k : Fin (2 * (m + 1)), w k = Fin.last m ↔ k.val = pos.val ∨ k.val = pos.val + 1) := by
  classical
  rcases hw with ⟨hcnt, hbetw⟩
  have h2 : (Finset.univ.filter fun k : Fin (2 * (m + 1)) => w k = Fin.last m).card = 2 :=
    hcnt (Fin.last m)
  rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hset⟩
  have hwa : w a = Fin.last m := by
    have ha : a ∈ Finset.univ.filter (fun k => w k = Fin.last m) := by rw [hset]; simp
    exact (Finset.mem_filter.mp ha).2
  have hwb : w b = Fin.last m := by
    have hb : b ∈ Finset.univ.filter (fun k => w k = Fin.last m) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hb).2
  have hadj : ∀ x y : Fin (2 * (m + 1)), x < y → w x = Fin.last m → w y = Fin.last m →
      x.val + 1 = y.val := by
    intro x y hxy hwx hwy
    by_contra hne
    have hxyv : x.val < y.val := Fin.lt_def.mp hxy
    let p : Fin (2 * (m + 1)) := ⟨x.val + 1, by omega⟩
    have hlt := hbetw x p y (Fin.lt_def.mpr (by dsimp only [p]; omega))
      (Fin.lt_def.mpr (by dsimp only [p]; omega)) (by rw [hwx, hwy])
    rw [hwx] at hlt
    have hv := Fin.lt_def.mp hlt
    simp only [Fin.val_last] at hv
    omega
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h1 := hadj a b hlt hwa hwb
    refine ⟨⟨a.val, by omega⟩, fun k => ?_⟩
    have hmem : k ∈ Finset.univ.filter (fun k => w k = Fin.last m) ↔ k = a ∨ k = b := by
      rw [hset]; simp
    rw [Finset.mem_filter] at hmem
    simp only [Finset.mem_univ, true_and] at hmem
    rw [hmem]
    constructor
    · rintro (rfl | rfl)
      · left; rfl
      · right; dsimp only; omega
    · rintro (hv | hv)
      · left; exact Fin.ext hv
      · right; exact Fin.ext (by dsimp only at hv; omega)
  · exact (hab heq).elim
  · have h1 := hadj b a hgt hwb hwa
    refine ⟨⟨b.val, by omega⟩, fun k => ?_⟩
    have hmem : k ∈ Finset.univ.filter (fun k => w k = Fin.last m) ↔ k = a ∨ k = b := by
      rw [hset]; simp
    rw [Finset.mem_filter] at hmem
    simp only [Finset.mem_univ, true_and] at hmem
    rw [hmem]
    constructor
    · rintro (rfl | rfl)
      · right; dsimp only; omega
      · left; rfl
    · rintro (hv | hv)
      · right; exact Fin.ext hv
      · left; exact Fin.ext (by dsimp only at hv; omega)

private lemma oddFubini_insertPair_inj {m : ℕ} :
    Function.Injective (fun p : Fin (2 * m + 1) × (Fin (2 * m) → Fin m) =>
      oddFubiniInsertPair p.1 p.2) := by
  rintro ⟨pos1, u1⟩ ⟨pos2, u2⟩ hEq
  have hpos : pos1 = pos2 := by
    by_contra hne
    have hne_val : pos1.val ≠ pos2.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have h1 : oddFubiniInsertPair pos1 u1 ⟨pos1.val, by omega⟩ = Fin.last m := by
        dsimp only [oddFubiniInsertPair]; simp
      have h2 : oddFubiniInsertPair pos2 u2 ⟨pos1.val, by omega⟩ =
          (u2 ⟨pos1.val, by omega⟩).castSucc := by
        dsimp only [oddFubiniInsertPair]; simp [hlt]
      have h3 := congrFun hEq ⟨pos1.val, by omega⟩
      dsimp only at h3
      rw [h1, h2] at h3
      exact ne_of_gt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) h3
    · have h1 : oddFubiniInsertPair pos2 u2 ⟨pos2.val, by omega⟩ = Fin.last m := by
        dsimp only [oddFubiniInsertPair]; simp
      have h2 : oddFubiniInsertPair pos1 u1 ⟨pos2.val, by omega⟩ =
          (u1 ⟨pos2.val, by omega⟩).castSucc := by
        dsimp only [oddFubiniInsertPair]; simp [hgt]
      have h3 := congrFun hEq ⟨pos2.val, by omega⟩
      dsimp only at h3
      rw [h1, h2] at h3
      exact ne_of_lt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last])) h3
  subst hpos
  have hu : u1 = u2 := by
    funext i
    by_cases h1 : i.val < pos1.val
    · have h3 := congrFun hEq ⟨i.val, by omega⟩
      dsimp only [oddFubiniInsertPair] at h3
      simp only [h1, ↓reduceDIte] at h3
      exact Fin.castSucc_inj.mp h3
    · have h3 := congrFun hEq ⟨i.val + 2, by omega⟩
      dsimp only [oddFubiniInsertPair] at h3
      have hn1 : ¬ (i.val + 2 < pos1.val) := by omega
      have hn2 : ¬ (i.val + 2 < pos1.val + 2) := by omega
      simp only [hn1, hn2, ↓reduceDIte] at h3
      have heq : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
      rw [heq] at h3
      exact Fin.castSucc_inj.mp h3
  exact Prod.ext rfl hu

private lemma oddFubini_stirling_decomp {m : ℕ} (w : Fin (2 * (m + 1)) → Fin (m + 1))
    (hw : oddFubiniIsStirlingWord w) :
    ∃ (pos : Fin (2 * m + 1)) (u : Fin (2 * m) → Fin m),
      oddFubiniIsStirlingWord u ∧ oddFubiniInsertPair pos u = w := by
  classical
  rcases oddFubini_stirling_last_adj w hw with ⟨pos, hlast⟩
  rcases hw with ⟨hcnt, hbetw⟩
  let u : Fin (2 * m) → Fin m := fun i =>
    if h1 : i.val < pos.val then
      ⟨(w ⟨i.val, by omega⟩).val, by
        have hne : w ⟨i.val, by omega⟩ ≠ Fin.last m := by
          intro heq; rw [hlast] at heq; dsimp only at heq; omega
        have : (w ⟨i.val, by omega⟩).val ≠ m := fun hv => hne (Fin.ext hv)
        omega⟩
    else
      ⟨(w ⟨i.val + 2, by omega⟩).val, by
        have hne : w ⟨i.val + 2, by omega⟩ ≠ Fin.last m := by
          intro heq; rw [hlast] at heq; dsimp only at heq; omega
        have : (w ⟨i.val + 2, by omega⟩).val ≠ m := fun hv => hne (Fin.ext hv)
        omega⟩
  have hrec : oddFubiniInsertPair pos u = w := by
    funext k
    dsimp only [oddFubiniInsertPair]
    by_cases h1 : k.val < pos.val
    · simp only [h1, ↓reduceDIte]
      apply Fin.ext
      dsimp only [u, Fin.val_castSucc]
      simp [h1]
    · by_cases h2 : k.val < pos.val + 2
      · simp only [h1, h2, ↓reduceDIte]
        exact ((hlast k).mpr (by omega)).symm
      · simp only [h1, h2, ↓reduceDIte]
        apply Fin.ext
        dsimp only [u, Fin.val_castSucc]
        have hn : ¬ (k.val - 2 < pos.val) := by omega
        simp only [hn, ↓reduceDIte]
        have hke : (⟨k.val - 2 + 2, by omega⟩ : Fin (2 * (m + 1))) = k := Fin.ext (by dsimp only; omega)
        rw [hke]
  have hu : oddFubiniIsStirlingWord u := by
    constructor
    · intro a
      trans (Finset.univ.filter fun k : Fin (2 * (m + 1)) => w k = a.castSucc).card
      swap
      · exact hcnt a.castSucc
      apply Finset.card_bij
        (fun (i : Fin (2 * m)) _ =>
          if i.val < pos.val then (⟨i.val, by omega⟩ : Fin (2 * (m + 1)))
          else ⟨i.val + 2, by omega⟩)
      · intro i hi
        have hui : u i = a := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases h1 : i.val < pos.val
        · simp only [h1, ↓reduceIte]
          apply Fin.ext
          have hv := congrArg Fin.val hui
          dsimp only [u] at hv
          simp only [h1, ↓reduceDIte] at hv
          simpa [Fin.val_castSucc] using hv
        · simp only [h1, ↓reduceIte]
          apply Fin.ext
          have hv := congrArg Fin.val hui
          dsimp only [u] at hv
          simp only [h1, ↓reduceDIte] at hv
          simpa [Fin.val_castSucc] using hv
      · intro i1 _ i2 _ hEq
        have hv := congrArg Fin.val hEq
        by_cases h1 : i1.val < pos.val <;> by_cases h2 : i2.val < pos.val
        · simp only [h1, h2, ↓reduceIte] at hv; exact Fin.ext hv
        · simp only [h1, h2, ↓reduceIte] at hv; omega
        · simp only [h1, h2, ↓reduceIte] at hv; omega
        · simp only [h1, h2, ↓reduceIte] at hv; exact Fin.ext (by omega)
      · intro k hk
        have hwk : w k = a.castSucc := (Finset.mem_filter.mp hk).2
        have hne : w k ≠ Fin.last m := by
          rw [hwk]
          exact ne_of_lt (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_last]))
        have hk_not_mid : ¬ (k.val = pos.val ∨ k.val = pos.val + 1) := by
          rw [← hlast k]; exact hne
        by_cases h1 : k.val < pos.val
        · refine ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · apply Fin.ext
            dsimp only [u]
            simp only [h1, ↓reduceDIte]
            have hv := congrArg Fin.val hwk
            simpa [Fin.val_castSucc] using hv
          · simp only [h1, ↓reduceIte]
        · refine ⟨⟨k.val - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · apply Fin.ext
            dsimp only [u]
            have hn : ¬ (k.val - 2 < pos.val) := by omega
            simp only [hn, ↓reduceDIte]
            have hke : (⟨k.val - 2 + 2, by omega⟩ : Fin (2 * (m + 1))) = k := Fin.ext (by dsimp only; omega)
            rw [hke]
            have hv := congrArg Fin.val hwk
            simpa [Fin.val_castSucc] using hv
          · have hn : ¬ (k.val - 2 < pos.val) := by omega
            simp only [hn, ↓reduceIte]
            exact Fin.ext (by dsimp only; omega)
    · intro i p q hip hpq hiq
      let lift : Fin (2 * m) → Fin (2 * (m + 1)) := fun x =>
        if x.val < pos.val then ⟨x.val, by omega⟩ else ⟨x.val + 2, by omega⟩
      have hlift_lt : ∀ x y : Fin (2 * m), x < y → lift x < lift y := by
        intro x y hxy
        have hv := Fin.lt_def.mp hxy
        rw [Fin.lt_def]
        dsimp only [lift]
        split_ifs <;> dsimp only <;> omega
      have hlift_w : ∀ x : Fin (2 * m), w (lift x) = (u x).castSucc := by
        intro x
        rw [← hrec]
        dsimp only [lift, oddFubiniInsertPair]
        by_cases hx : x.val < pos.val
        · simp only [hx, ↓reduceIte, ↓reduceDIte]
        · have hn1 : ¬ (x.val + 2 < pos.val) := by omega
          have hn2 : ¬ (x.val + 2 < pos.val + 2) := by omega
          simp only [hx, ↓reduceIte, hn1, hn2, ↓reduceDIte]
          have hxe : (⟨x.val + 2 - 2, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by dsimp only; omega)
          rw [hxe]
      have hlt := hbetw (lift i) (lift p) (lift q) (hlift_lt i p hip) (hlift_lt p q hpq)
        (by rw [hlift_w, hlift_w, hiq])
      rw [hlift_w, hlift_w] at hlt
      exact Fin.castSucc_lt_castSucc_iff.mp hlt
  exact ⟨pos, u, hu, hrec⟩

private lemma oddFubiniSecondOrderEulerian_succ {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    oddFubiniSecondOrderEulerian (m + 1) (d + 1) =
      (d + 1) * oddFubiniSecondOrderEulerian m (d + 1) +
        (2 * m + 1 - d) * oddFubiniSecondOrderEulerian m d := by
  classical
  unfold oddFubiniSecondOrderEulerian
  let U := Finset.univ.filter fun u : Fin (2 * m) → Fin m => oddFubiniIsStirlingWord u
  let Pairs := ((Finset.univ : Finset (Fin (2 * m + 1))) ×ˢ U).filter
    (fun p => oddFubiniStirlingDescents (oddFubiniInsertPair p.1 p.2) = d + 1)
  have hbij : (Finset.univ.filter fun w : Fin (2 * (m + 1)) → Fin (m + 1) =>
      oddFubiniIsStirlingWord w ∧ oddFubiniStirlingDescents w = d + 1).card = Pairs.card := by
    symm
    apply Finset.card_bij (fun p _ => oddFubiniInsertPair p.1 p.2)
    · rintro ⟨pos, u⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hdesc⟩
      have hu : oddFubiniIsStirlingWord u := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, oddFubini_isStirlingWord_insertPair pos u hu, hdesc⟩
    · intro p1 _ p2 _ hEq
      exact oddFubini_insertPair_inj hEq
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwS, hwD⟩
      rcases oddFubini_stirling_decomp w hwS with ⟨pos, u, hu, hrec⟩
      refine ⟨(pos, u), ?_, hrec⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩, ?_⟩
      rw [hrec]
      exact hwD
  rw [hbij]
  rw [← Finset.card_filter_add_card_filter_not (s := Pairs) (p := fun p => oddFubiniIsDescPos p.2 p.1)]
  congr 1
  · let U1 := U.filter (fun u => oddFubiniStirlingDescents u = d + 1)
    have hU1 : U1 = Finset.univ.filter (fun u : Fin (2 * m) → Fin m =>
        oddFubiniIsStirlingWord u ∧ oddFubiniStirlingDescents u = d + 1) := by
      ext u; simp [U1, U]
    rw [← hU1]
    have hfib : (Pairs.filter (fun p => oddFubiniIsDescPos p.2 p.1)).card =
        Finset.sum U1 (fun u => ((Pairs.filter (fun p => oddFubiniIsDescPos p.2 p.1)).filter
          (fun p => p.2 = u)).card) := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      ext ⟨pos, u⟩
      simp only [Finset.mem_filter, Pairs, U1, U, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨fun h => ⟨h, h.1.1, ?_⟩, fun h => h.1⟩
      have hdesc := h.1.2
      rw [oddFubini_descents_insertPair hm pos u, if_pos h.2] at hdesc
      exact hdesc
    rw [hfib]
    have hconst : ∀ u ∈ U1,
        ((Pairs.filter (fun p => oddFubiniIsDescPos p.2 p.1)).filter (fun p => p.2 = u)).card = d + 1 := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huU, hdu⟩
      have hcard_dp : (Finset.univ.filter (oddFubiniIsDescPos u)).card = d + 1 := by
        have := oddFubini_card_descPos hm u
        simpa [hdu] using this
      rw [← hcard_dp]
      apply Finset.card_bij (fun p _ => p.1)
      · rintro ⟨pos, u'⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2⟩
      · rintro ⟨pos1, u1⟩ hp1 ⟨pos2, u2⟩ hp2 hEq
        have hu1 : u1 = u := (Finset.mem_filter.mp hp1).2
        have hu2 : u2 = u := (Finset.mem_filter.mp hp2).2
        exact Prod.ext hEq (hu1.trans hu2.symm)
      · intro pos hpos
        have hdp : oddFubiniIsDescPos u pos := (Finset.mem_filter.mp hpos).2
        refine ⟨(pos, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_univ, true_and, and_true]
        refine ⟨⟨huU, ?_⟩, hdp⟩
        rw [oddFubini_descents_insertPair hm pos u, if_pos hdp, hdu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  · let U0 := U.filter (fun u => oddFubiniStirlingDescents u = d)
    have hU0 : U0 = Finset.univ.filter (fun u : Fin (2 * m) → Fin m =>
        oddFubiniIsStirlingWord u ∧ oddFubiniStirlingDescents u = d) := by
      ext u; simp [U0, U]
    rw [← hU0]
    have hfib : (Pairs.filter (fun p => ¬ oddFubiniIsDescPos p.2 p.1)).card =
        Finset.sum U0 (fun u => ((Pairs.filter (fun p => ¬ oddFubiniIsDescPos p.2 p.1)).filter
          (fun p => p.2 = u)).card) := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      ext ⟨pos, u⟩
      simp only [Finset.mem_filter, Pairs, U0, U, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨fun h => ⟨h, h.1.1, ?_⟩, fun h => h.1⟩
      have hdesc := h.1.2
      rw [oddFubini_descents_insertPair hm pos u, if_neg h.2] at hdesc
      omega
    rw [hfib]
    have hconst : ∀ u ∈ U0,
        ((Pairs.filter (fun p => ¬ oddFubiniIsDescPos p.2 p.1)).filter (fun p => p.2 = u)).card =
          2 * m + 1 - d := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huU, hdu⟩
      have hcard_dp : (Finset.univ.filter (oddFubiniIsDescPos u)).card = d := by
        have := oddFubini_card_descPos hm u
        simpa [hdu] using this
      have hcard_ndp : (Finset.univ.filter (fun pos => ¬ oddFubiniIsDescPos u pos)).card =
          2 * m + 1 - d := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * m + 1))))
          (p := oddFubiniIsDescPos u)
        rw [Finset.card_univ, Fintype.card_fin, hcard_dp] at hsum
        omega
      rw [← hcard_ndp]
      apply Finset.card_bij (fun p _ => p.1)
      · rintro ⟨pos, u'⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2⟩
      · rintro ⟨pos1, u1⟩ hp1 ⟨pos2, u2⟩ hp2 hEq
        have hu1 : u1 = u := (Finset.mem_filter.mp hp1).2
        have hu2 : u2 = u := (Finset.mem_filter.mp hp2).2
        exact Prod.ext hEq (hu1.trans hu2.symm)
      · intro pos hpos
        have hndp : ¬ oddFubiniIsDescPos u pos := (Finset.mem_filter.mp hpos).2
        refine ⟨(pos, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_univ, true_and, and_true]
        refine ⟨⟨huU, ?_⟩, hndp⟩
        rw [oddFubini_descents_insertPair hm pos u, if_neg hndp, hdu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma oddFubiniSecondOrderEulerian_eq_zero_of_gt {m : ℕ} (hm : 1 ≤ m) :
    ∀ d : ℕ, m < d → oddFubiniSecondOrderEulerian m d = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro d hd
    by_cases hm0 : m = 0
    · subst hm0
      exact oddFubiniSecondOrderEulerian_one_ne (by omega)
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [oddFubiniSecondOrderEulerian_succ hm1 d']
      rw [ih hm1 (d' + 1) (by omega), ih hm1 d' (by omega)]
      simp

private lemma oddFubini_choose_step (m d r : ℕ) (hd : d ≤ m) (hr : r ≤ m + 1) :
    d * d.choose r + (2 * m + 1 - d) * (d + 1).choose r =
      (2 * (m + 1) - r - 1) * d.choose r +
        (if r = 0 then 0 else (2 * (m + 1) - r) * d.choose (r - 1)) := by
  cases r with
  | zero =>
    simp only [Nat.choose_zero_right, mul_one, ↓reduceIte, add_zero]
    omega
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ d k]
    have habs : (k + 1) * d.choose (k + 1) = (d - k) * d.choose k := by
      have h := Nat.choose_succ_right_eq d k
      linarith
    by_cases hkd : k ≤ d
    · zify [hd, hr, hkd, (by omega : d ≤ 2 * m + 1), (by omega : k + 1 ≤ 2 * (m + 1)),
        (by omega : 1 ≤ 2 * (m + 1) - (k + 1))] at habs ⊢
      linarith
    · have hc1 : d.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : d.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hc1, hc2]
      simp

private lemma oddFubini_bridge (j : ℕ) (hj : 1 ≤ j) :
    ∀ r : ℕ, r ≤ j →
      oddFubiniWeakCount j (2 * j - r) =
        Finset.sum (Finset.range (j + 1)) (fun d => oddFubiniSecondOrderEulerian j d * d.choose r) := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      intro r hr
      have hcases : r = 0 ∨ r = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [oddFubiniWeakCount_one_two, Finset.sum_range_succ,
          oddFubiniSecondOrderEulerian_zero (le_refl 1), oddFubiniSecondOrderEulerian_one_one]
      · simp [oddFubiniWeakCount_one_one, Finset.sum_range_succ,
          oddFubiniSecondOrderEulerian_zero (le_refl 1), oddFubiniSecondOrderEulerian_one_one]
    · have hm : 1 ≤ m := by omega
      intro r hr
      have h2m : 2 * (m + 1) - r = (2 * m - r) + 2 := by omega
      have hrecW : oddFubiniWeakCount (m + 1) (2 * (m + 1) - r) =
          (2 * (m + 1) - r) * oddFubiniWeakCount m (2 * (m + 1) - r - 1) +
            (2 * (m + 1) - r - 1) * oddFubiniWeakCount m (2 * (m + 1) - r - 2) := by
        have h1 : 2 * m - r + 1 = 2 * (m + 1) - r - 1 := by omega
        have h2 : 2 * m - r = 2 * (m + 1) - r - 2 := by omega
        have h := oddFubiniWeakCount_succ m (2 * m - r)
        rw [← h2m, h1, h2] at h
        exact h
      rw [hrecW]
      have hterm1 : (2 * (m + 1) - r) * oddFubiniWeakCount m (2 * (m + 1) - r - 1) =
          Finset.sum (Finset.range (m + 1)) (fun d =>
            oddFubiniSecondOrderEulerian m d *
              (if r = 0 then 0 else (2 * (m + 1) - r) * d.choose (r - 1))) := by
        by_cases hr0 : r = 0
        · subst hr0
          simp only [↓reduceIte, mul_zero, Finset.sum_const_zero]
          have hgt : 2 * (m + 1) - 0 - 1 = 2 * m + 1 := by omega
          rw [hgt]
          have hzero : oddFubiniWeakCount m (2 * m + 1) = 0 := by
            classical
            unfold oddFubiniWeakCount
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro g _ ⟨hsurj, _, _⟩
            have hle := Fintype.card_le_of_surjective g hsurj
            simp only [Fintype.card_fin] at hle
            omega
          rw [hzero, mul_zero]
        · simp only [hr0, ↓reduceIte]
          have heq : 2 * (m + 1) - r - 1 = 2 * m - (r - 1) := by omega
          rw [heq, ih hm (r - 1) (by omega), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
      have hterm2 : (2 * (m + 1) - r - 1) * oddFubiniWeakCount m (2 * (m + 1) - r - 2) =
          Finset.sum (Finset.range (m + 1)) (fun d =>
            oddFubiniSecondOrderEulerian m d * ((2 * (m + 1) - r - 1) * d.choose r)) := by
        by_cases hrm : r = m + 1
        · subst hrm
          have hlt : 2 * (m + 1) - (m + 1) - 2 < m := by omega
          rw [oddFubiniWeakCount_eq_zero_of_lt hlt, mul_zero]
          symm
          apply Finset.sum_eq_zero
          intro d hd
          rw [Finset.mem_range] at hd
          rw [Nat.choose_eq_zero_of_lt hd]
          ring
        · have heq : 2 * (m + 1) - r - 2 = 2 * m - r := by omega
          rw [heq, ih hm r (by omega), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
      rw [hterm1, hterm2, add_comm, ← Finset.sum_add_distrib]
      have hstep_sum :
          Finset.sum (Finset.range (m + 1)) (fun d =>
            oddFubiniSecondOrderEulerian m d * ((2 * (m + 1) - r - 1) * d.choose r) +
              oddFubiniSecondOrderEulerian m d *
                (if r = 0 then 0 else (2 * (m + 1) - r) * d.choose (r - 1))) =
          Finset.sum (Finset.range (m + 1)) (fun d =>
            oddFubiniSecondOrderEulerian m d *
              (d * d.choose r + (2 * m + 1 - d) * (d + 1).choose r)) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.mem_range] at hd
        rw [← mul_add, oddFubini_choose_step m d r (by omega) hr]
      rw [hstep_sum]
      have hRHS_expand :
          Finset.sum (Finset.range (m + 1 + 1)) (fun d =>
            oddFubiniSecondOrderEulerian (m + 1) d * d.choose r) =
          Finset.sum (Finset.range (m + 1)) (fun d =>
            oddFubiniSecondOrderEulerian (m + 1) (d + 1) * (d + 1).choose r) := by
        rw [Finset.sum_range_succ', oddFubiniSecondOrderEulerian_zero (by omega), zero_mul, add_zero]
      rw [hRHS_expand]
      have hRHS_rec :
          Finset.sum (Finset.range (m + 1)) (fun d =>
            oddFubiniSecondOrderEulerian (m + 1) (d + 1) * (d + 1).choose r) =
          Finset.sum (Finset.range (m + 1)) (fun d =>
            (d + 1) * oddFubiniSecondOrderEulerian m (d + 1) * (d + 1).choose r) +
          Finset.sum (Finset.range (m + 1)) (fun d =>
            (2 * m + 1 - d) * oddFubiniSecondOrderEulerian m d * (d + 1).choose r) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d _
        rw [oddFubiniSecondOrderEulerian_succ hm d, add_mul]
      rw [hRHS_rec]
      have hshift :
          Finset.sum (Finset.range (m + 1)) (fun d =>
            (d + 1) * oddFubiniSecondOrderEulerian m (d + 1) * (d + 1).choose r) =
          Finset.sum (Finset.range (m + 1)) (fun d =>
            d * oddFubiniSecondOrderEulerian m d * d.choose r) := by
        have h1 := Finset.sum_range_succ'
          (fun d => d * oddFubiniSecondOrderEulerian m d * d.choose r) (m + 1)
        have h2 := Finset.sum_range_succ
          (fun d => d * oddFubiniSecondOrderEulerian m d * d.choose r) (m + 1)
        have hzero_hi : oddFubiniSecondOrderEulerian m (m + 1) = 0 :=
          oddFubiniSecondOrderEulerian_eq_zero_of_gt hm (m + 1) (by omega)
        simp only [zero_mul, add_zero] at h1
        rw [hzero_hi] at h2
        simp only [mul_zero, zero_mul, add_zero] at h2
        linarith
      rw [hshift, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring

theorem wishpool_solution : wishpool_target_prop := by
  intro j hj
  rw [oddFubini_strictCount_eq_sum_weakCount j]
  have hreindex :
      Finset.sum (Finset.range (2 * j + 1)) (fun b => oddFubiniWeakCount j b) =
        Finset.sum (Finset.range (j + 1)) (fun r => oddFubiniWeakCount j (2 * j - r)) := by
    have hsplit : Finset.range (2 * j + 1) =
        Finset.range j ∪ (Finset.range (j + 1)).image (fun r => 2 * j - r) := by
      ext b
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hb
        by_cases hlt : b < j
        · exact Or.inl hlt
        · exact Or.inr ⟨2 * j - b, by omega, by omega⟩
      · rintro (hlt | ⟨r, hr, rfl⟩)
        · omega
        · omega
    have hdisj : Disjoint (Finset.range j) ((Finset.range (j + 1)).image (fun r => 2 * j - r)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      rw [Finset.mem_range] at hb1
      rcases Finset.mem_image.mp hb2 with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : Finset.sum (Finset.range j) (fun b => oddFubiniWeakCount j b) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact oddFubiniWeakCount_eq_zero_of_lt (Finset.mem_range.mp hb)
    rw [hzero, zero_add, Finset.sum_image]
    intro r1 hr1 r2 hr2 hEq
    rw [Finset.mem_coe, Finset.mem_range] at hr1 hr2
    dsimp only at hEq
    omega
  rw [hreindex]
  have hbridge :
      Finset.sum (Finset.range (j + 1)) (fun r => oddFubiniWeakCount j (2 * j - r)) =
        Finset.sum (Finset.range (j + 1)) (fun r =>
          Finset.sum (Finset.range (j + 1)) (fun d =>
            oddFubiniSecondOrderEulerian j d * d.choose r)) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact oddFubini_bridge j hj r (by rw [Finset.mem_range] at hr; omega)
  rw [hbridge, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_range] at hd
  rw [← Finset.mul_sum]
  congr 1
  have hchoose_sum : Finset.sum (Finset.range (j + 1)) (fun r => d.choose r) =
      Finset.sum (Finset.range (d + 1)) (fun r => d.choose r) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro r _ hrnot
    rw [Finset.mem_range] at hrnot
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hchoose_sum, Nat.sum_range_choose]
