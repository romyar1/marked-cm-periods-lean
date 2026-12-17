import ColmezArithmetic.SeparationVacuumBase
import ColmezArithmetic.SeparationVacuumPower

/-!
# Specialization of the theta group at two embeddings

The common algebraic point is automatically killed by (2N)², since
the section map to the first fibre is injective. The proof of that
injectivity adapts Axiom Math, revision c578e9b1,
`Lib/Shimura/Uniformisation/DivisionPointDescent.lean`, to an
arbitrary map from the spectrum of a valuation ring to a field.
-/

noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical MonoidalCategory
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {N : ℕ} (D : PowerBase N) {E : Type} [Field E] [CMType E] [WeilData E]
    (X : PullbackModel E N D.Sections D.J) (b : D.FibreMap X)

omit [WeilData E] in
theorem section_injective : Function.Injective b.change.pullSection := by
  have : IsDominant b.base := by
    rw [← Spec.map_preimage b.base]
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr ?_⟩
    exact le_trans (RingHom.injective_iff_ker_eq_bot _ |>.mp
      (Spec.preimage b.base).hom.injective).le bot_le
  intro v w he
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated (X := Spec (of D.k)) (f := v.left) (g := w.left)
    D.A.hom ((Over.w v).trans (Over.w w).symm) b.base
  rw [← b.change.pullSection_comp, ← b.change.pullSection_comp, he]

include b in
theorem fibre_pulled (hΛ : X.u.lattice = realLattice E Unit) : X.Pulled := by
  obtain ⟨I,L,hp,he⟩ := D.pulled
  refine ⟨hΛ,I,L.pull b.π.left,?_,?_⟩
  · intro T x y
    have h := hp (b.change.pointEquiv x) (b.change.pointEquiv y)
    rw [← map_add, ← map_sub, ← map_zero (b.change.pointEquiv (T := T))] at h
    exact h
  · rw [b.sections.picClass_eq, he]
    change (L.pull (b.π.left ≫ ((2 * N) • 𝟙 D.A).left)).picClass =
      (L.pull (((2 * N) • 𝟙 X.A).left ≫ b.π.left)).picClass
    rw [b.change.nsmul_id_comp]

theorem point_torsion (hΛ : X.u.lattice = realLattice E Unit) (hN : N ≠ 0)
    {u : Unit → E} (hu : N • u ∈ idealLattice E Unit) (z : D.Points)
    (hz : b.change.pullSection z = X.u.expMap (halfPoint N u)) : (2 * N)^2 • z = 0 := by
  apply D.section_injective X b
  rw [map_nsmul, map_zero, hz, ← map_nsmul, ← X.u.eq_zero_iff, hΛ]
  exact half_torsion hN u hu

variable {E' : Type} [Field E'] [CMType E'] [WeilData E']
    (Y : PullbackModel E' N D.Sections D.J) (b' : D.FibreMap Y)

theorem projective (hΛ : X.u.lattice = realLattice E Unit) (hN : N ≠ 0)
    (u : Unit → E) (u' : Unit → E') (hu : N • u ∈ idealLattice E Unit)
    (z : D.Points) (hz : b.change.pullSection z = X.u.expMap (halfPoint N u))
    (hz' : b'.change.pullSection z = Y.u.expMap (halfPoint N u')) : X.Projective Y u u' := by
  obtain ⟨G,hG⟩ := D.perm_exists hN z (D.point_torsion X b hΛ hN hu z hz)
  intro f g hf hg
  exact ⟨G,D.represents X b z u hz G hG f hf,D.represents Y b' z u' hz' G hG g hg⟩

end PowerBase
end Colmez.Vacuum
