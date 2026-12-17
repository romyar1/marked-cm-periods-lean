import ColmezArithmetic.SeesawVacuum

/-!
# The neighboring lattice in the zero term

The integral lift identifies the image of the integral orthogonal
complement exactly. The inverse unitary matrix identifies any system
of representatives with the quotient in the finite Weil formula.
We obtain the unweighted sum with a single nonzero prefactor.
The target formula is the neighboring-lattice step of Axiom Math,
`New.UpperBound.Seesaw.AdmissibleEvaluation`.
-/

noncomputable section

open New New.Space New.Space.Splitting New.stdLattice Matrix Prod

namespace Colmez.Seesaw

variable {E n m p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {s : n → ℤˣ} {s₀ : m → ℤˣ} {V : Space E n s} {W : Space E m s₀}
    (D : V.Splitting W p) (g : Gf E m) (C : Matrix p m (𝔸f E))

/-- The lattice image of the integral orthogonal complement is exactly
the unitary transform of the standard lattice. -/
theorem neighbour_lattice (hB : IsIntMatrix (Ô E) (frameLift D g C)) (w : m → 𝔸f E) :
    (∃ b : p → 𝔸f E, nullFrame D *ᵥ b + midFrame D *ᵥ w ∈ stdLattice E n) ↔
    g⁻¹.val.val *ᵥ w ∈ stdLattice E m := by
  constructor
  · rintro ⟨b, hb⟩
    have h : (frameLift D g C)ᴴ *ᵥ (nullFrame D *ᵥ b + midFrame D *ᵥ w) ∈ stdLattice E m :=
      hB.conjTranspose.mulVec hb
    have h₁ : (nullFrame D)ᴴ * nullFrame D = 0 := by
      rw [nullFrame_adjoint]
      simp [nullFrame, ← RingHom.coe_snd, ← Matrix.map_mul]
    have h₂ : (nullFrame D)ᴴ * midFrame D = 0 := by
      simpa using congrArg Matrix.conjTranspose (midFrame_orthogonal D)
    rw [U.inv_val_eq_conjTranspose]
    simpa only [frameLift, conjTranspose_add, conjTranspose_mul, add_mulVec, ← mulVec_mulVec,
      mulVec_add, show ∀ t, (nullFrame D)ᴴ *ᵥ nullFrame D *ᵥ t = 0 by
        intro t; rw [mulVec_mulVec, h₁, zero_mulVec],
      show ∀ t, (nullFrame D)ᴴ *ᵥ midFrame D *ᵥ t = 0 by
        intro t; rw [mulVec_mulVec, h₂, zero_mulVec],
      show ∀ t, (midFrame D)ᴴ *ᵥ nullFrame D *ᵥ t = 0 by
        intro t; rw [mulVec_mulVec, midFrame_orthogonal, zero_mulVec],
      show ∀ t, (midFrame D)ᴴ *ᵥ midFrame D *ᵥ t = t by
        intro t; rw [mulVec_mulVec, midFrame_isometry, one_mulVec],
      zero_add, add_zero, mulVec_zero] using h
  · intro ht
    refine ⟨C *ᵥ g⁻¹.val.val *ᵥ w, ?_⟩
    have h : frameLift D g C *ᵥ (g⁻¹.val.val *ᵥ w) ∈ stdLattice E n := hB.mulVec ht
    rw [frameLift, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, add_comm] at h
    simpa using h

variable [WeilData E] {R : Type*} [Fintype R] (r : R → m → 𝔸f E)

omit [WeilData E] [Fintype R] in
/-- The inverse images of the representatives parametrize the quotient
of the standard lattice by its intersection with the inverse image. -/
theorem neighbour_classes (t : R → stdLattice E m)
    (ht : ∀ a, g.val.val *ᵥ (t a).val = r a)
    (hrep : ∀ z ∈ stdLattice E m, ∃! a, g.val.val *ᵥ z - r a ∈ stdLattice E m) :
    Function.Bijective (fun a ↦ (t a : stdLattice E m ⧸
      ((stdLattice E m).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E m))) := by
  let H : AddSubgroup (stdLattice E m) :=
    ((stdLattice E m).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E m)
  have he (z : stdLattice E m) (a : R) :
      (t a : stdLattice E m ⧸ H) = z ↔ g.val.val *ᵥ z.val - r a ∈ stdLattice E m := by
    rw [← ht a, ← mulVec_sub, eq_comm, QuotientAddGroup.eq_iff_sub_mem]
    rfl
  apply (Function.bijective_iff_existsUnique _).mpr
  intro u
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective u
  exact (existsUnique_congr (he z)).mpr (hrep z z.2)

/-- Express the finite Weil transform using any complete set of
representatives in the neighboring lattice. -/
theorem neighbour_weil_sum (U : Space E m s₀)
    (hr : ∀ a, g⁻¹.val.val *ᵥ r a ∈ stdLattice E m)
    (hrep : ∀ z ∈ stdLattice E m, ∃! a, g.val.val *ᵥ z - r a ∈ stdLattice E m) :
    U.ω (1, g) U.vacElem = (finMultiplier g / ‖finMultiplier g‖ ^ 2) •
      ∑ a, U.finHeisenbergOp (r a) U.vacElem := by
  let t : R → stdLattice E m := fun a ↦ ⟨_, hr a⟩
  have ht (a) : g.val.val *ᵥ (t a).val = r a := smul_inv_smul g (r a)
  have bij := neighbour_classes g r t ht hrep
  rw [U.omega_vacElem_sum (g := g), ← finsum_comp _ bij, finsum_eq_sum_of_fintype]
  simp only [U.finHeisenbergOp_mulVec_out_vacElem (g := g) (x := t _) rfl, ht]

/-- The neighboring-lattice identity for the finite projection.
The integral lift and a system of representatives are the only
finite geometric inputs. -/
theorem neighbour_zeroTerm_sum {γ : G E s} (hγ : D.IsAdapted γ 1)
    (hB : IsIntMatrix (Ô E) (frameLift D g C))
    (hr : ∀ a, g⁻¹.val.val *ᵥ r a ∈ stdLattice E m)
    (hrep : ∀ z ∈ stdLattice E m, ∃! a, g.val.val *ᵥ z - r a ∈ stdLattice E m) :
    ∃ c ≠ (0 : ℂ), adaptedProjection D γ V.vacElem =
      c • ∑ a, W.finHeisenbergOp (r a) W.vacElem := by
  obtain ⟨c, hc, he⟩ := adaptedProjection_line D γ g C hγ hB
  rw [he, neighbour_weil_sum g r W hr hrep, smul_smul]
  refine ⟨_, ?_, rfl⟩
  exact mul_ne_zero hc (div_ne_zero (finMultiplier_ne_zero g)
    (pow_ne_zero _ (by simp [finMultiplier_ne_zero])))

end Colmez.Seesaw
