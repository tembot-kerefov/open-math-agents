import FormalConjectures.ErdosProblems.«151»

-- Problem: Erdős Problem 151
-- Credit: @tembot-kerefov

/-- Base case up to 39 (computational). -/
lemma base_le_39 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : n ≤ 39) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  sorry

/-- K4-free + triangle degree ≤ 3 via Property B. -/
lemma k4free_deg_le_3 (n : ℕ) (G : SimpleGraph (Fin n))
    (h : G.CliqueFree 4)
    (hdeg : ∀ e, True) :  -- placeholder
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  sorry

theorem OMA.solution : type_of% @Erdos151.erdos_151 := by
  intro n G
  by_cases hn : n ≤ 39
  · exact base_le_39 n G hn
  · sorry

/-- Induction step: remove 1 or 2 vertices from a large clique. -/
lemma induction_step (n : ℕ) (G : SimpleGraph (Fin n))
    (hn : 39 < n)
    (hω : 4 ≤ G.cliqueNumber)
    (ih : ∀ m < n, ∀ G' : SimpleGraph (Fin m),
      cliqueTransversalNumber G' ≤ m - Erdos151.H m) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  sorry

theorem OMA.solution : type_of% @Erdos151.erdos_151 := by
  intro n G
  by_cases hn : n ≤ 39
  · exact base_le_39 n G hn
  · by_cases hfree : G.CliqueFree 4
    · sorry  -- k4free cases
    · exact induction_step n G (by omega) (by sorry) (by sorry)
