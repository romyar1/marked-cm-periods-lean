import Lib.Weil.DualPair.GaloisLawTo
import Lib.Weil.Construction.VacuumProjections

/-!
# Semilinear transport of the finite vacuum representation

Construct the operator on a system of representatives of finite
lattice cosets by orthogonality. The integral sign and the Weyl
cocycle show that the formula holds for every representative.
No transport of the sign at nonintegral arguments is required.
-/

noncomputable section
open New New.Space New.stdLattice NumberField Matrix Finset
open scoped Classical Matrix
namespace Colmez.Vacuum

variable {I U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- Prescribe a semilinear map on a linearly independent family,
using a complement for the span. -/
private theorem extend (σ : ℂ →+* ℂ) (b : I → U) (hb : LinearIndependent ℂ b) (b' : I → W) :
    ∃ L : U →ₛₗ[σ] W, ∀ i, L (b i) = b' i := by
  let f := Finsupp.linearCombination ℂ b
  have hf : f.ker = ⊥ := LinearMap.ker_eq_bot.mpr
    (linearIndependent_iff_injective_finsuppLinearCombination.mp hb)
  let τ : (I →₀ ℂ) →ₛₗ[σ] (I →₀ ℂ) := Finsupp.mapRange.linearMap σ.toSemilinearMap
  let g := Finsupp.linearCombination ℂ b'
  refine ⟨g ∘ₛₗ τ ∘ₛₗ f.leftInverse, fun i => ?_⟩
  have hi : f (Finsupp.single i 1) = b i := by simp [f]
  have hτ : τ (Finsupp.single i 1) = Finsupp.single i 1 := by
    ext j
    by_cases h : i = j <;> simp [τ, h, RingHom.toSemilinearMap]
  rw [← hi, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.leftInverse_apply_of_inj hf, hτ]
  simp [g]

variable {E E' n : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) (V' : Space E' n ε)

private theorem independent :
    LinearIndependent ℂ (fun q : (n → 𝔸f E) ⧸ stdLattice E n =>
      V.finHeisenbergOp q.out V.vacElem) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  have h₁ := congrArg (V.dataInner (V.finHeisenbergOp i.out V.vacElem)) h
  have hr (q : (n → 𝔸f E) ⧸ stdLattice E n) :
      (q.out : (n → 𝔸f E) ⧸ stdLattice E n) = q := Quotient.out_eq _
  simpa [map_sum, V.dataInner_finHeisenbergOp_rep_vacElem hr, hi] using h₁

/-- Translation by an integral lattice vector changes the chosen Weyl
translate by the lattice sign and the half-pairing phase. -/
private theorem shifted (c : ℂ) (x y : n → 𝔸f E) (hy : y ∈ stdLattice E n) :
    V.ϱ (finVec x) (c • V.vacElem) =
      (semichar y * selfDualAddChar E (half * star y ⬝ᵥ x)) •
        V.ϱ (finVec (x+y)) (c • V.vacElem) := by
  calc V.ϱ (finVec x) (c • V.vacElem)
      = V.ϱ (finVec x) (V.finHeisenbergOp y (c • V.vacElem)) := by
        rw [map_smul (V.finHeisenbergOp y), finHeisenbergOp_vacElem hy]
    _ = _ := by
      simp only [finHeisenbergOp, _root_.smul_apply, map_smul, rho_finVec_rho_finVec, smul_smul]
      rw [mul_assoc c, mul_comm c]

omit [DecidableEq n] in
private theorem phase_ne (x y : n → 𝔸f E) :
    semichar y * selfDualAddChar E (half * star y ⬝ᵥ x) ≠ 0 :=
  mul_ne_zero (isOfFinOrder_semichar y).isUnit.ne_zero (norm_pos_iff.mp
    (by rw [norm_selfDualAddChar]; exact one_pos))

variable {σ : ℂ →+* ℂ} {β : 𝔸f E →+ 𝔸f E'}

structure Phases (σ : ℂ →+* ℂ) (β : 𝔸f E →+ 𝔸f E') (n : Type) [Fintype n] : Prop where
  lattice : ∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n
  sign : ∀ y ∈ stdLattice E n, σ (semichar y) = semichar (β ∘ y)
  cocycle : ∀ x y : n → 𝔸f E, σ (selfDualAddChar E (half * star y ⬝ᵥ x)) =
    selfDualAddChar E' (half * star (β ∘ y) ⬝ᵥ (β ∘ x))

private theorem on_representatives (c : ℂ) :
    ∃ L : 𝒮 V →ₛₗ[σ] 𝒮 V', ∀ q : (n → 𝔸f E) ⧸ stdLattice E n,
      L (V.ϱ (finVec q.out) V.vacElem) = V'.ϱ (finVec (β ∘ q.out)) (c • V'.vacElem) := by
  obtain ⟨L,hL⟩ := extend σ _ (independent V)
    (fun q => σ (semichar q.out) • V'.ϱ (finVec (β ∘ q.out)) (c • V'.vacElem))
  refine ⟨L, fun q => ?_⟩
  apply smul_right_injective _ ((map_ne_zero σ).mpr (isOfFinOrder_semichar q.out).isUnit.ne_zero)
  simpa only [finHeisenbergOp, _root_.smul_apply, map_smulₛₗ] using hL q

theorem on_translates (H : Phases σ β n) (c : ℂ) :
    ∃ L : 𝒮 V →ₛₗ[σ] 𝒮 V', ∀ x : n → 𝔸f E,
      L (V.ϱ (finVec x) V.vacElem) = V'.ϱ (finVec (β ∘ x)) (c • V'.vacElem) := by
  obtain ⟨L,hL⟩ := on_representatives V V' (σ := σ) (β := β) c
  refine ⟨L, fun x => ?_⟩
  let q : (n → 𝔸f E) ⧸ stdLattice E n := x
  let y := x - q.out
  have hy : y ∈ stdLattice E n := QuotientAddGroup.eq_iff_sub_mem.mp
    (show q = (q.out : (n → 𝔸f E) ⧸ stdLattice E n) from (Quotient.out_eq _).symm)
  have he : q.out + y = x := add_sub_cancel ..
  have he' : β ∘ q.out + β ∘ y = β ∘ x := by
    rw [← he]
    ext i
    simp only [Function.comp_apply, Pi.add_apply, map_add]
  have h := hL q
  have h₁ := shifted V 1 q.out y hy
  rw [one_smul, he] at h₁
  rw [h₁, map_smulₛₗ, shifted V' c _ _ (H.lattice _ hy), he', map_mul, H.sign _ hy,
    H.cocycle] at h
  exact smul_right_injective _ (phase_ne _ _) h


unseal New.Space.finitePart in
/-- It suffices to test additive and scalar identities on the ordinary
Weyl translates of the vacuum. -/
theorem span_rho :
    V.finitePart ≤ Submodule.span ℂ (Set.range fun x : n → 𝔸f E => V.ϱ (finVec x) V.vacElem) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact Submodule.smul_mem _ (semichar x) (Submodule.subset_span ⟨x, rfl⟩)

/-- The semilinear map on the full model scales translations on the
finite part and has the required value on the vacuum. -/
theorem operator (H : Phases σ β n) (c : ℂ) :
    ∃ L : 𝒮 V →ₛₗ[σ] 𝒮 V', V.ScalesTranslationsTo V' σ β L ∧
      L V.vacElem = c • V'.vacElem := by
  obtain ⟨L,hL⟩ := on_translates V V' H c
  refine ⟨L, ⟨fun hx => H.sign _ hx, ?_, ?_⟩, ?_⟩
  · intro f hf
    refine Submodule.span_induction (p := fun f _ => L f ∈ V'.finitePart)
      ?_ ?_ ?_ ?_ (span_rho V hf)
    · rintro _ ⟨x,rfl⟩
      rw [hL]
      exact rho_finVec_mem_finitePart _ (V'.finitePart.smul_mem c V'.vacElem_mem_finitePart)
    · exact (map_zero L).symm ▸ V'.finitePart.zero_mem
    · intro f g _ _ hf hg
      rw [map_add]
      exact V'.finitePart.add_mem hf hg
    · intro a f _ hf
      rw [map_smulₛₗ]
      exact V'.finitePart.smul_mem _ hf
  · intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (span_rho V hf)
    · rintro _ ⟨y,rfl⟩ x
      have ha : β ∘ (x+y) = β ∘ x + β ∘ y := funext fun i => map_add β (x i) (y i)
      rw [rho_finVec_rho_finVec, map_smulₛₗ, hL, ha, hL, rho_finVec_rho_finVec, H.cocycle]
    · simp
    · intro f g _ _ hf hg x
      rw [map_add, map_add, hf, hg, map_add, map_add]
    · intro a f _ hf x
      rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hf]
  · have h0 := hL 0
    have hb : β ∘ (0 : n → 𝔸f E) = 0 := funext fun _ => map_zero β
    rw [hb] at h0
    simpa [finVec] using h0

end Colmez.Vacuum
