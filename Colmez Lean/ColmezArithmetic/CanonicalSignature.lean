import ColmezArithmetic.CanonicalSignatureAction
import ColmezArithmetic.CanonicalTangentHeight

/-!
# The signature on the tangent space of an abelian scheme

The characteristic polynomials can be taken directly on points over
the dual numbers. Equality with the product over a CM type is equivalent
to the tangent representation of that type. A generic Lie chart gives
the same polynomials in any finite set of coordinates.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat SharedLean.CM
open scoped Classical
namespace Colmez
variable {L : Type} [Field L] [NumberField L]

instance tangentFinite (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] (σ : L →+* ℂ) :
    FiniteDimensional ℂ (complexTangent A σ) := by
  obtain ⟨n,hs⟩ := IsAbelianScheme.exists_relativeDimension_numberRing A
  obtain ⟨V,z,m,h⟩ := exists_isLieChart (O := ℤ) hs (genericBase L)
  have hz : IsLieChart A (genericBase L) V z (fun a => (m a).map (𝟙 (of L))) := h (by simp)
  exact Module.Finite.equiv (tangentChart σ hz)

def tangentRepresentation (E : Type) [Field E] [NumberField E]
    (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A] (σ : L →+* ℂ) :
    𝓞 E →+* Module.End ℂ (complexTangent A σ) where
  toFun a :=
    { toFun x := ⟨a • x.val,IsInfinitesimal.smul x.property a⟩
      map_add' x y := Subtype.ext (smul_add a x.val y.val)
      map_smul' c x := Subtype.ext (ModuleObj.comp_smul (dualScale (tangentBase_eq σ) c) a x.val).symm }
  map_one' := LinearMap.ext fun x => Subtype.ext (one_smul (𝓞 E) x.val)
  map_mul' a b := LinearMap.ext fun x => Subtype.ext (mul_smul a b x.val)
  map_zero' := LinearMap.ext fun x => Subtype.ext (zero_smul (𝓞 E) x.val)
  map_add' a b := LinearMap.ext fun x => Subtype.ext (add_smul a b x.val)

variable {E : Type} [Field E] [NumberField E]
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (σ : L →+* ℂ) (S : EmbeddingType E)

def HasSignature (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (σ : L →+* ℂ) (S : EmbeddingType E) : Prop :=
  ∀ a : 𝓞 E, (tangentRepresentation E A σ a).charpoly =
    ∏ τ : ↥S.val, (Polynomial.X - Polynomial.C (τ.val (a : E)))

theorem signature_iff_tangentType :
    HasSignature A σ S ↔ HasTangentType A σ S := by
  unfold HasSignature
  rw [Signature.charpoly_iff (tangentRepresentation E A σ)
    (fun τ : ↥S.val => τ.val) Subtype.val_injective]
  exact ⟨fun ⟨F,hF⟩ => ⟨F,fun a v => congrArg Subtype.val (hF a v)⟩,
    fun ⟨F,hF⟩ => ⟨F,fun a v => Subtype.ext (hF a v)⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left,V)} {m : 𝓞 E → Matrix ι ι (of L)}
    (hz : IsLieChart A (genericBase L) V z m)
include hz

set_option maxHeartbeats 1300000 in
theorem tangentRepresentation_charpoly (a : 𝓞 E) :
    (tangentRepresentation E A σ a).charpoly = ((m a).map σ).charpoly := by
  let b := (Fintype.equivFin ι).symm
  let T := tangentChart σ (hz.reindex b)
  let D := Matrix.reindex b.symm b.symm ((m a).map σ)
  have he : T.conj D.mulVecLin = tangentRepresentation E A σ a := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := T.surjective x
    rw [LinearEquiv.conj_apply_apply,T.symm_apply_apply]
    exact Subtype.ext (tangentChart_action σ (hz.reindex b) a v)
  rw [← he,T.charpoly_conj,Matrix.charpoly_mulVecLin,Matrix.charpoly_reindex]

theorem tangentType_iff_charpoly :
    HasTangentType A σ S ↔ ∀ a : 𝓞 E, ((m a).map σ).charpoly =
      ∏ τ : ↥S.val, (Polynomial.X - Polynomial.C (τ.val (a : E))) := by
  rw [← signature_iff_tangentType,HasSignature]
  exact forall_congr' fun a => by rw [tangentRepresentation_charpoly σ hz a]

omit hz in
theorem HasSignature.height_eq [IsCMField E] {σ : L →+* ℂ} {S : EmbeddingType E}
    (h : HasSignature A σ S) : faltingsHeight A = typeHeight S :=
  ((signature_iff_tangentType σ S).mp h).height_eq

end Colmez
