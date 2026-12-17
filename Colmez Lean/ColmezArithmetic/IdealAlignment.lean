import ColmezArithmetic.TorusAction
import ColmezArithmetic.IdealDegree
import SharedLean.CM.IdealDual

/-!
# Multiplications from the inclusion of CM lattices

Use common coordinates on two complex tori with period lattices IJ and J.
If the complex multiplications respecting the lattices extend over the
base, their pairing laws hold on the integral schemes.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped nonZeroDivisors
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {n : ℕ} {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {I : Ideal (𝓞 E)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]

namespace CMPoints
variable (X : CMPoints A e σ) (Y : CMPoints B e σ)

structure Alignment (I : Ideal (𝓞 E)) where
  J : FractionalIdeal (𝓞 E)⁰ E
  ne : J ≠ 0
  t : E →+ (Fin n → ℂ)
  injective : Function.Injective t
  equivariant : ∀ c z : E, t (c * z) = cmMul e σ c (t z)
  source : ∀ v, X.u v = 0 ↔ v ∈ (idealGroup ((I : FractionalIdeal (𝓞 E)⁰ E) * J)).map t
  target : ∀ v, Y.u v = 0 ↔ v ∈ (idealGroup J).map t

variable {X Y} (D : X.Alignment Y I)

include D in
theorem Alignment.forward (hi : I ≠ ⊥) (u : Module.Dual (𝓞 E) I) (v : Fin n → ℂ)
    (hv : X.u v = 0) : Y.u (cmMul e σ (dual_scalar E hi u) v) = 0 := by
  obtain ⟨z,hz,rfl⟩ := (D.source v).mp hv
  exact (D.target _).mpr ⟨_,dual_scalar_mem hi u D.J hz,D.equivariant _ z⟩

include D in
theorem Alignment.backward (x : I) (v : Fin n → ℂ)
    (hv : Y.u v = 0) : X.u (cmMul e σ x.val v) = 0 := by
  obtain ⟨z,hz,rfl⟩ := (D.target v).mp hv
  have hx : (x.val : E) ∈ (I : FractionalIdeal (𝓞 E)⁰ E) :=
    FractionalIdeal.mem_coeIdeal_of_mem _ x.prop
  exact (D.source _).mpr ⟨_,FractionalIdeal.mul_mem_mul hx (show z ∈ D.J from hz),
    D.equivariant _ z⟩

include D in
set_option maxHeartbeats 1000000 in
theorem Alignment.maps (hi : I ≠ ⊥) (h : X.Extensions Y) (k : Y.Extensions X) :
    ∃ M : IdealMaps I A B, ∀ v, X.u v ≫ M.forward I.subtype = Y.u v := by
  choose f hf hfl using fun u => h _ (D.forward hi u)
  choose g hg hgl using fun x => k _ (D.backward x)
  let M : IdealMaps I A B :=
    { forward := f, backward := g, add := hf, add' := hg
      linear := fun u => X.linear Y (hfl u)
      linear' := fun x => Y.linear X (hgl x)
      eval := fun u x => X.compose Y (hfl u) (hgl x) (dual_scalar_eval hi u x)
      incl := fun x => Y.compose X (hgl x) (hfl I.subtype) (by rw [dual_scalar_incl,mul_one]) }
  refine ⟨M,fun v => ?_⟩
  change X.u v ≫ f I.subtype = Y.u v
  rw [hfl I.subtype,dual_scalar_incl,cmMul_one]

end CMPoints
end Colmez
