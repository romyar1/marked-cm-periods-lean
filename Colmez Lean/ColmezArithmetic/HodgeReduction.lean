import ColmezArithmetic.CotangentFrame
import ColmezArithmetic.HodgeFiber

/-!
# Hodge inclusions give the local generators of the integral Lie lattice

In a trivialization of the rank-one integral de Rham module, reduction
of the Hodge inclusion gives an equivariant injection of the cotangent
space into the scalar extension of the CM integers. This suffices for
the cyclic frame used in the index formula.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez Module
open scoped Classical
namespace Colmez
attribute [local instance] Ideal.Quotient.field
variable {E L ι : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (e : ι → E →ₐ[ℚ] L) (M : Submodule (𝓞 L) (ι → L)) (hs : StableLie e M)

def HodgeFibers (hs : StableLie e M) : Prop :=
  ∀ (P : Ideal (𝓞 L)) [P.IsMaximal],
    HodgeInclusion (quotAction (fun i => integralLabel (e i)) M hs P)

theorem cotangent_of_hodge (hfg : M.FG) (h : HodgeFibers e M hs) :
    CotangentCyclic e M hs := by
  intro P hp
  have hi := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField L)
  have hn : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hi
  have hk : (P.absNorm : 𝓞 L ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem P)
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite (𝓞 L ⧸ P) (M ⧸ (P • ⊤ : Submodule (𝓞 L) M)) :=
    Module.Finite.of_restrictScalars_finite (𝓞 L) (𝓞 L ⧸ P) _
  obtain ⟨ξ,hξ⟩ := (h P).cyclic _ hn hk
  exact ⟨ξ,hξ.ge⟩

theorem frame_of_hodge [DecidableEq ι] (hfg : M.FG) (h : HodgeFibers e M hs)
    (hp : ∀ (i : ι) (y : L), Pi.single i y ∈ M ↔ y ∈ (algebraMap (𝓞 L) L).range) :
    CyclicFrame e M :=
  frame_of_cotangent e M hs hfg (cotangent_of_hodge e M hs hfg h) hp

end Colmez
