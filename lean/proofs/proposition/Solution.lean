import Target

private lemma rat_lcm_eq_one_of_ne_zero {α : Type} (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, f x ≠ 0) : s.lcm f = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs1 : s.lcm f = 1 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rw [hs1, lcm_one_right]
    exact normalize_eq_one.mpr (isUnit_iff_ne_zero.mpr ha0)

private lemma card_conjugatesOf_ne_zero_rat {G : Type} [Group G] [Fintype G] (x : G) :
    (Nat.card (conjugatesOf x) : ℚ) ≠ 0 := by
  have : Nonempty (conjugatesOf x) := ⟨⟨x, IsConj.refl x⟩⟩
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)

private lemma group_card_two_center_ne_bot {G : Type} [Group G] [Fintype G]
    (hcard : Nat.card G = 2) : Subgroup.center G ≠ ⊥ := by
  classical
  intro hbot
  have hfc : Fintype.card G = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hne : ∃ a : G, a ≠ 1 := by
    by_contra hall
    push Not at hall
    have : Fintype.card G ≤ 1 := by
      have : Subsingleton G := ⟨fun x y => by rw [hall x, hall y]⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  rcases hne with ⟨a, ha1⟩
  have hcover : ∀ g : G, g = 1 ∨ g = a := by
    intro g
    by_contra h
    push Not at h
    have hcard3 : ({1, a, g} : Finset G).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h.2.symm]
      · simp [ha1.symm, h.1.symm]
    have hle : ({1, a, g} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
    omega
  have ha_center : a ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    rcases hcover g with rfl | rfl
    · simp
    · rfl
  rw [hbot, Subgroup.mem_bot] at ha_center
  exact ha1 ha_center

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h2 := (h 2).mpr ⟨2, by omega, by norm_num⟩
  rcases h2 with ⟨G, _, _, hbot, hratio⟩
  have hlcm : (Finset.univ : Finset G).lcm (fun x : G => (Nat.card (conjugatesOf x) : ℚ)) = 1 :=
    rat_lcm_eq_one_of_ne_zero Finset.univ _ (fun x _ => card_conjugatesOf_ne_zero_rat x)
  rw [hlcm, div_one] at hratio
  have hcard : Nat.card G = 2 := by exact_mod_cast hratio
  exact group_card_two_center_ne_bot hcard hbot
