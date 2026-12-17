import ColmezArithmetic.IntegralIsogeny
import SharedLean.CM.IdealNorm

/-!
# Prime-to-p factorizations from the CM ideal action

For an inclusion of CM lattices IJ ⊆ J, the multiplications
IJ → J are indexed by the dual of I and J → IJ by I itself.
The pairing law on these two families gives all factorizations,
including the norm identity at primes dividing the index.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]

structure IdealMaps (I : Ideal (𝓞 E)) (A B : Over (Spec (of (𝓞 L))))
    [AddObj A] [AddObj B] [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] where
  forward : Module.Dual (𝓞 E) I → (A ⟶ B)
  backward : I → (B ⟶ A)
  add : ∀ u, IsAdditive (forward u)
  add' : ∀ x, IsAdditive (backward x)
  linear : ∀ u, CMLinear E (forward u)
  linear' : ∀ x, CMLinear E (backward x)
  eval : ∀ u x, forward u ≫ backward x = u x • 𝟙 A
  incl : ∀ x, backward x ≫ forward I.subtype = (x : 𝓞 E) • 𝟙 B

namespace IdealMaps
variable {I : Ideal (𝓞 E)} {A B : Over (Spec (of (𝓞 L)))} [AddObj A] [AddObj B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] (M : IdealMaps I A B)

omit [NumberField L] in
theorem factor (hi : I ≠ ⊥) {p : ℕ} (hp : p.Prime) :
    CMFactor E p (M.forward I.subtype) I.absNorm := by
  obtain ⟨u,x,m,hx,hm,hu⟩ := exists_ideal_evaluation hi hp
  obtain ⟨a,b,ha,hb,he⟩ := prime_to_norm hp hm hu
  refine ⟨x,m,m,a,b,M.forward u,M.backward x,M.add u,M.add' x,M.linear u,
    M.linear' x,hx,hm,hm,ha,hb,?_,?_,he⟩
  · rw [M.eval,hu]
  · rw [← M.incl,← Category.assoc,M.eval,hu,M.linear]

def isogeny (hi : I ≠ ⊥)
    (h : ∀ σ : L →+* ℂ, letI := M.add I.subtype
      Nat.card (compHom (M.forward I.subtype) (T := Over.mk (complexBase σ))).ker = I.absNorm) :
    IntegralIsogeny E A B where
  f := M.forward I.subtype
  additive := M.add I.subtype
  linear := M.linear I.subtype
  degree := I.absNorm
  degree_ne := mt Ideal.absNorm_eq_zero_iff.mp hi
  kernel := h
  factor _ hp := M.factor hi hp

end IdealMaps
end Colmez
