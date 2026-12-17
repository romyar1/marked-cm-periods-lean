import ColmezArithmetic.SeesawNeighbour
import ColmezArithmetic.SeesawGluing

/-!
# Projection with the string shift and the neighboring lattice

The input to a pair evaluation is translated by the fixed string map
and by the finite Fourier displacement. The adjoint lift annihilates
the string map. An entrywise comparison of the remaining denominators
away from the gluing prime gives the prescribed conjugate denominator.
All input translations use the same scalar and family of output lifts.
-/

noncomputable section

open New New.Space New.Space.Splitting New.WeilData New.stdLattice Matrix Fintype

namespace Colmez.Seesaw

variable {E n m p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {s : n → ℤˣ} {s₀ : m → ℤˣ} {V : Space E n s} {W : Space E m s₀}
    (D : V.Splitting W p) (g : Gf E m) (C : Matrix p m (𝔸f E))

/-- The finite projection matrix of the neighboring lattice. -/
def neighbourMatrix : Matrix m n (𝔸f E) := g.val.val * (frameLift D g C)ᴴ

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
/-- On a displacement vanishing over the gluing prime, only the
entries away from this prime matter for the denominator comparison. -/
theorem projection_denominator (A : Matrix m n (𝔸f E)) (d : n → 𝔸f E) (b e : 𝔸f E)
    (hmatch : ∀ i j, ∃ u ∈ Ô E, b * A i j * (1-e) = u * d j)
    (x : n → 𝔸f E) (hx : ∀ j, d j * x j ∈ Ô E) (he : e • x = 0) :
    b • (A *ᵥ x) ∈ stdLattice E m := by
  intro i
  change b * ∑ j, A i j * x j ∈ Ô E
  rw [Finset.mul_sum]
  apply (Ô E).sum_mem
  intro j _
  obtain ⟨u, hu, hum⟩ := hmatch i j
  have h : (1-e) * x j = x j := by
    have hz : e * x j = 0 := congrFun he j
    rw [sub_mul, one_mul, hz, sub_zero]
  rw [← mul_assoc, ← h, ← mul_assoc, hum, mul_assoc]
  exact mul_mem hu (hx j)

omit [DecidableEq m] in
/-- Orthogonality of displacements with disjoint conjugation-stable
supports, written using the projector at the gluing prime. -/
theorem support_orthogonal {e : 𝔸f E} (he : star e = e)
    {x y : m → 𝔸f E} (hx : e • x = x) (hy : e • y = 0) :
    star x ⬝ᵥ y = 0 := by
  rw [← hx, star_smul, he, smul_dotProduct, ← dotProduct_smul, hy, dotProduct_zero]

variable [WeilData E]

/-- The shifted translate needed for a pair. The extra Heisenberg
phase has finite order, and the shift has zero projection. -/
theorem projected_string_translate (γ : New.G E s)
    (hB : IsIntMatrix (Ô E) (frameLift D g C))
    (τ : n → 𝔸f E) (hτ : (frameLift D g C)ᴴ *ᵥ τ = 0) (x : n → 𝔸f E) :
    adaptedProjection D γ (V.finHeisenbergOp τ (V.finHeisenbergOp x V.vacElem)) = 0 ∨
    ∃ ξ : ℂ, IsOfFinOrder ξ ∧
      adaptedProjection D γ (V.finHeisenbergOp τ (V.finHeisenbergOp x V.vacElem)) =
        ξ • W.finHeisenbergOp (neighbourMatrix D g C *ᵥ x)
          (adaptedProjection D γ V.vacElem) := by
  rw [finHeisenbergOp_finHeisenbergOp, map_smul]
  have h := insertZero_translate D g C (Fock.realWeil (Fock.blockU γ.1) Fock.vacVector)
    hB (τ + x)
  rw [mulVec_add, hτ, zero_add, mulVec_mulVec] at h
  unfold adaptedProjection neighbourMatrix
  rcases h with hz | ⟨ξ, hξ, he⟩
  · exact Or.inl (by rw [hz, smul_zero])
  right
  rw [he, smul_smul]
  refine ⟨_, ?_, rfl⟩
  exact (isOfFinOrder_ψf _).mul hξ

variable {G Q : Type} [Fintype G] [Fintype Q] [AddCommGroup Q]
    {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- A local evaluation estimate for all input translates with the
row denominators `d`. Its hypotheses involve integral matrices,
lattice representatives, support and the fixed shift. No formula for
the projected vacuum or its translates is assumed. -/
theorem neighbour_evaluation (γ : New.G E s) (hγ : D.IsAdapted γ 1)
    (hB : IsIntMatrix (Ô E) (frameLift D g C))
    (τ : n → 𝔸f E) (hτ : (frameLift D g C)ᴴ *ᵥ τ = 0)
    (𝔪 : Modulus E) (z : (m → 𝔪.ResidueRing) → m → Ô E) (hz : ∀ t, 𝔪.reduction ∘ z t = t)
    (a : G → m → 𝔸f E) (y : Q → m → 𝔸f E)
    (hr : ∀ r : G × Q, g⁻¹.val.val *ᵥ (a r.1 + y r.2) ∈ stdLattice E m)
    (hrep : ∀ w ∈ stdLattice E m, ∃! r : G × Q,
      g.val.val *ᵥ w - (a r.1 + y r.2) ∈ stdLattice E m)
    (hy : ∀ i, star 𝔪.generator.val • y i ∈ stdLattice E m)
    (ha : ∀ i k, y (i+k) - (y i + y k) ∈ stdLattice E m)
    (hi : ∀ i k, y i - y k ∈ stdLattice E m → i = k)
    (e : 𝔸f E) (he : star e = e) (hea : ∀ r, e • a r = a r) (hey : ∀ i, e • y i = 0)
    (d : n → 𝔸f E)
    (hmatch : ∀ i j, ∃ u ∈ Ô E,
      star 𝔪.generator.val * neighbourMatrix D g C i j * (1-e) = u * d j)
    (L : 𝒮 W →ₗ[ℂ] A) :
    ∃ c ≠ (0 : ℂ), ∀ x : n → 𝔸f E, (∀ j, d j * x j ∈ Ô E) → e • x = 0 →
    ∃ b : (m → 𝔪.ResidueRing) → ℂ,
      (∀ t, IsIntegral ℤ ((card 𝔪.ResidueRing : ℂ)^card m * b t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (b t)‖ ≤ 1) ∧
      L (adaptedProjection D γ (V.finHeisenbergOp τ (V.finHeisenbergOp x V.vacElem))) =
        c • ∑ t, b t • L (vacuumGlue W a
          (W.finHeisenbergOp (residueDisplacement 𝔪 (z t)) W.vacElem)) := by
  obtain ⟨c, hc, hf⟩ := neighbour_zeroTerm_sum D g C (fun r : G × Q ↦ a r.1 + y r.2)
    hγ hB hr hrep
  refine ⟨c * (card Q : ℂ), mul_ne_zero hc (Nat.cast_ne_zero.mpr card_ne_zero), ?_⟩
  intro x hx hex
  have hdis (i k) : star (y i) ⬝ᵥ a k = 0 := by
    rw [star_dotProduct, support_orthogonal he (hea k) (hey i), star_zero]
  apply projected_vacuum_cost 𝔪 W z hz a y hy ha hi hdis c _ hf L
  rcases projected_string_translate D g C γ hB τ hτ x with hzero | ⟨ξ, hξ, hξx⟩
  · exact Or.inl (by rw [hzero, map_zero])
  refine Or.inr ⟨ξ, neighbourMatrix D g C *ᵥ x, hξ,
    projection_denominator _ d _ e hmatch x hx hex, ?_, by rw [hξx, map_smul]⟩
  intro k
  apply support_orthogonal he (hea k)
  rw [← mulVec_smul, hex, mulVec_zero]

end Colmez.Seesaw
