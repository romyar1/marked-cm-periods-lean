import ColmezArithmetic.SeparationSeedSigned
import Lib.General.Geometry.GeometricPoints

/-!
# An integral generator is visible on each complex fibre

The complex base point of a number ring is dense. Smoothness lifts
density to the abelian scheme and reducedness lets the complex readings
separate global sections. The argument follows Axiom Math c578e9b1,
Apache 2.0, `Lib/Shimura/AbelianScheme/NumberRingDimension.lean`
and `Lib/Shimura/ArcExtension.lean`.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] {H : IntegralSection A}
    {σ : L →+* ℂ} (C : H.Chart σ E)

theorem separating : IsSeparatingFamily (fun z => (C.e z).left) := by
  let f := σ.comp (algebraMap (𝓞 L) L)
  have hi : Function.Injective f := σ.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have hb : IsDenseFamily (fun _ : Unit => complexBase σ) := by
    have hd : DenseRange (complexBase σ) := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (by change RingHom.ker f ≤ _; rw [(RingHom.injective_iff_ker_eq_bot f).1 hi]; exact bot_le)
    apply Dense.mono _ hd
    rintro _ ⟨t,rfl⟩
    exact ⟨(),congrArg (complexBase σ) (Subsingleton.elim _ _)⟩
  refine ⟨GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom,
    hb.of_fibres A.hom fun _ y hy => ?_⟩
  obtain ⟨z,hz⟩ := C.onto (Over.homMk y hy)
  exact ⟨z,congrArg CommaMorphism.left hz⟩

theorem read_injective : Function.Injective C.read := by
  intro r t h
  refine H0_ext fun {i} hr ht => C.separating.pointFn_ext hr ht ?_
  intro z hi
  have he := congrFun h z
  unfold read at he
  have h' := mul_left_cancel₀ (C.frame z).ne_zero he
  rw [r.property.1.2 i (C.index z) _ _ hi (C.inside z),
    t.property.1.2 i (C.index z) _ _ hi (C.inside z),h']

theorem read_ne_zero : C.read H.S ≠ 0 := by
  intro hz
  have h : H.S = 0 := C.read_injective (hz.trans (show C.read 0 = 0 from by
    funext z
    change (C.frame z).val * 0 = (0 : ℂ)
    rw [mul_zero]).symm)
  obtain ⟨u,hu⟩ := H.unit_multiple
  rw [hu] at h
  apply u.ne_zero
  simpa using congrArg (fun r => H.basis.repr r ()) h

open New.ThetaTori New.WeilData Filter Topology
open scoped ComplexConjugate

def signedFactor (E : Type) [Field E] [CMType E] [WeilData E] : TorusSpace E → ℂ :=
  canonicalMultiplier (fockForm (InfinitePlace E × Unit))
    (.pi fun x => conj (Φ x.1 (traceOne : E)) • .proj x)

variable {C} {j : H.I} (R : C.Local j)

set_option maxHeartbeats 850000 in
theorem Local.signed_of_multiplier
    (hol : ∀ z, HolomorphicAt (fun w => (C.e w).left) z)
    (aut : R.F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E)) : C.Signed := by
  let b : TorusSpace E →L[ℂ] TorusSpace E := .pi fun x => conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : TorusSpace E) (x : InfinitePlace E × Unit) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  refine ⟨(mem_thetaSpace_iff_isThetaFunction hb).mp ⟨fun z => ?_,?_⟩,C.read_ne_zero⟩
  · let i := C.index z
    have hi := C.inside z
    obtain ⟨h₀,h₁⟩ := hol z (H.S.property.1.1 i) hi
    apply ((R.F.analytic z i hi).mul h₁).differentiableAt.congr_of_eventuallyEq
    filter_upwards [h₀] with w hw
    exact (R.reading w i hw).symm
  · intro l hl z
    let i := C.index z
    have hi := C.inside z
    have hp : C.e (z + l) = C.e z := by rw [map_add,(C.kernel _).mpr hl,add_zero]
    rw [← R.reading (z+l) i (by rw [hp]; exact hi),hp,aut _ hl z i hi,
      mul_assoc, R.reading z i hi]
    rfl

end Colmez.Vacuum.IntegralSection.Chart
