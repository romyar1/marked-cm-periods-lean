import ColmezArithmetic.CotangentFrame
import Lib.CM.Colmez.TangentMatrixAlgebra

/-!
# Stability of the integral Lie lattice in an eigenchart

An endomorphism of the scheme acts on the integral tangent space.
In an eigenchart its matrix is diagonal, so the lattice occurring in
the index comparison is stable under componentwise multiplication.
-/
noncomputable section
open New New.Arakelov New.Colmez CategoryTheory AlgebraicGeometry CommRingCat
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez.HodgeChart
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {n : ℕ} {e : Fin n → E →ₐ[ℚ] L} {C D : HodgeChart L n}

theorem stable_of_diagonal [ModuleObj (𝓞 E) C.A]
    {m : 𝓞 E → Matrix (Fin n) (Fin n) (of L)}
    (h : IsLieChart C.A (genericBase L) C.V C.z m)
    (hl : ∀ a : 𝓞 E, ∀ i, m a i i = e i a)
    (hd : ∀ a i j, i ≠ j → m a i j = 0) : StableLie e C.lattice := by
  intro a v hv
  have hm : m a = Matrix.diagonal (fun i => (e i a : L)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, hl]
    rw [Matrix.diagonal_apply_ne _ hij, hd a i j hij]
  have ht := HasTangentMatrix.mulVec_mem_lieLattice h h (HasTangentMatrix.smul_id h a) hv
  rw [hm] at ht
  exact (show (Matrix.diagonal (fun i => e i a)).mulVec v = (fun i => e i a * v i)
    from funext fun i => Matrix.mulVec_diagonal _ _ _) ▸ ht

theorem Isogeny.stable (u : Isogeny C D e)
    (hd : ∀ a i j, i ≠ j → u.m a i j = 0) : StableLie e C.lattice := by
  let := u.action
  exact stable_of_diagonal (C := C) u.hC u.label hd

theorem Isogeny.stable' (u : Isogeny C D e)
    (hd : ∀ a i j, i ≠ j → u.m' a i j = 0) : StableLie e D.lattice := by
  let := u.action'
  exact stable_of_diagonal (C := D) u.hD u.label' hd

end Colmez.HodgeChart
