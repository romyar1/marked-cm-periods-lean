/-
The comparison of division groups adapts Axiom Math c578e9b1,
New/Derivatives/Vacuum/PhysicalCMDivisionGalois.lean, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilCyclic
import New.Derivatives.Vacuum.PhysicalCMDivisionGalois

/-!
# The Galois action on the marked division groups

The finite-level endomorphism theorem applies after the Cartesian
comparison of points, followed by the comparison with any algebraic
closure of the field of definition.
-/
noncomputable section
open New New.Space New.Variety NumberField AlgebraicGeometry CategoryTheory Filter
open scoped Topology
namespace Colmez
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (.of ℂ))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {u : Uniformisation A (InfinitePlace E × Unit → ℂ)}
    (lat : u.lattice = realLattice E Unit)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj A ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) X.hom)

include lat act hp dim in
set_option maxHeartbeats 1450000 in
theorem marked_division_galois
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (m : ℕ) (hm : 0 < m) :
    (∀ σ : Gal(L/K), ∃ c : 𝓞 E, ∀ x, divisionGalois X m σ x = c • x) ∧
    (∀ᶠ σ : Gal(L/K) in 𝓝 1, divisionGalois (O := 𝓞 E) X m σ = 1) := by
  let e₀ := ERH.CMReduction.divisionEquiv_of_complex_fibre hp m
  obtain ⟨_,bij,cont⟩ := division_embedding_and_open_kernel (L := L) (O := 𝓞 E) X dim m hm
  let e := (LinearEquiv.ofBijective _ bij).trans e₀.symm
  have ker (z) : u.expMap z = 0 ↔ z ∈ realLattice E Unit := by
    rw [← lat,u.eq_zero_iff]
  refine ⟨fun g => ?_,cont⟩
  obtain ⟨c,hc⟩ := Vacuum.WeilComparison.division_scalar u.expMap u.surjective ker act hm.ne'
    (e.conj (divisionGalois X m g))
  refine ⟨c,fun x => e.injective ?_⟩
  have eqn : e ((divisionGalois X m g) (e.symm (e x))) = c • e x := hc (e x)
  rwa [e.symm_apply_apply,← map_smul] at eqn

end Colmez
