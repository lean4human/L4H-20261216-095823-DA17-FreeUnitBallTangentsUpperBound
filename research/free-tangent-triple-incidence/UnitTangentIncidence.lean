import UnitTangentTarget
import Mathlib

namespace UnitTangentIncidence

noncomputable def support {n : ℕ} (c : Fin n → Point61) (L : Set Point61) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => tangent61 (c i) L)

private theorem support_eq {n : ℕ} (c : Fin n → Point61) {L : Set Point61}
    {I : Finset (Fin n)} (tangent : ∀ i ∈ I, tangent61 (c i) L)
    (avoids : ∀ i, i ∉ I → Disjoint L (ball61 (c i))) :
    support c L = I := by
  classical
  ext i
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra notMem
    obtain ⟨p, hp, _⟩ := h
    exact Set.disjoint_left.mp (avoids i notMem) hp.1 hp.2
  · exact tangent i

theorem support_card {n : ℕ} (c : Fin n → Point61) {L : Set Point61}
    (free : L ∈ free61 c) : (support c L).card = 4 := by
  obtain ⟨_, I, size, tangent, avoids⟩ := free
  rwa [support_eq c tangent avoids]

theorem free_finite {n : ℕ} (c : Fin n → Point61) (general : general61 c) :
    (free61 c).Finite := by
  let Four := {I : Finset (Fin n) // I.card = 4}
  let fibers (I : Four) := {L | line61 L ∧ ∀ i ∈ I.val, tangent61 (c i) L}
  have finite := Set.finite_iUnion (fun I : Four => general.2.1 I.val I.property)
  apply finite.subset
  intro L h
  obtain ⟨line, I, size, tangent, _⟩ := h
  exact Set.mem_iUnion.mpr ⟨⟨I,size⟩,show L ∈ fibers ⟨I,size⟩ from ⟨line,tangent⟩⟩

private theorem subsets_as_filter {α : Type*} [DecidableEq α] [Fintype α]
    (S : Finset α) (k : ℕ) :
    S.powersetCard k =
      ((Finset.univ : Finset α).powersetCard k).filter (fun T => T ⊆ S) := by
  ext T
  simp [Finset.mem_powersetCard, and_comm]

/-- Each free tangent is counted four times by its supporting triples. -/
theorem count_by_triples {n : ℕ} (c : Fin n → Point61) (general : general61 c) :
    4 * (free61 c).ncard =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
        {L ∈ free61 c | T ⊆ support c L}.ncard := by
  classical
  let F := (free_finite c general).toFinset
  let triples := (Finset.univ : Finset (Fin n)).powersetCard 3
  have agree (T : Finset (Fin n)) :
      {L ∈ free61 c | T ⊆ support c L}.ncard =
      (F.filter (fun L => T ⊆ support c L)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext L
    simp [F]
  simp_rw [agree]
  have fcard : (free61 c).ncard = F.card := Set.ncard_eq_toFinset_card _ (free_finite c general)
  rw [fcard]
  calc
    4 * F.card = ∑ L ∈ F, ((support c L).powersetCard 3).card := by
      rw [Finset.sum_congr rfl (fun L h => show ((support c L).powersetCard 3).card = 4 by
        rw [Finset.card_powersetCard, support_card c (by simpa [F] using h)]
        decide)]
      simp [Nat.mul_comm]
    _ = ∑ L ∈ F, ∑ T ∈ triples, if T ⊆ support c L then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro L _
      rw [subsets_as_filter (support c L) 3, Finset.card_filter]
    _ = ∑ T ∈ triples, (F.filter (fun L => T ⊆ support c L)).card := by
      rw [Finset.sum_comm]
      simp only [Finset.card_filter]

theorem upper_bound_of_triple_cap {n M : ℕ} (c : Fin n → Point61)
    (general : general61 c)
    (cap : ∀ T : Finset (Fin n), T.card = 3 →
      {L ∈ free61 c | T ⊆ support c L}.ncard ≤ M) :
    4 * (free61 c).ncard ≤ n.choose 3 * M := by
  classical
  rw [count_by_triples c general]
  calc
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, M :=
      Finset.sum_le_sum (fun T h => cap T (Finset.mem_powersetCard.mp h).2)
    _ = _ := by simp [Finset.card_powersetCard]

end UnitTangentIncidence

#print axioms UnitTangentIncidence.count_by_triples
#print axioms UnitTangentIncidence.upper_bound_of_triple_cap
