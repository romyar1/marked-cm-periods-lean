import ColmezArithmetic.RectBlocks
import ColmezArithmetic.RectIsolation
import ColmezArithmetic.SeparationTraceIndex

/-!
# Exact denominator at all primes above one rational prime

The trace row is integral and the opposite column becomes integral on
multiplication by a generator of the relative different at p. The product
is a rational integer prime to p, so both integral elements are units at
all primes above p. Their absolute norms retain the same information.
-/

noncomputable section
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez.Rect

variable {p : ℕ} {L : Type} [Field L] [NumberField L]

def absNorm (c : L) : ℝ := |(Algebra.norm ℚ c : ℝ)|

def PrimeNorm (p : ℕ) (x : ℝ) : Prop := ∃ n : ℕ, ¬ p ∣ n ∧ x = n

theorem prime_norm_pair (hp : p.Prime) {a : ℤ} (ha : ¬(p : ℤ) ∣ a)
    {x y : L} (hx : x ∈ (algebraMap (𝓞 L) L).range)
    (hy : y ∈ (algebraMap (𝓞 L) L).range) (he : x * y = (a : L)) :
    PrimeNorm p (absNorm x) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have huv : u * v = (a : 𝓞 L) := by
    apply (IsFractionRing.injective (𝓞 L) L)
    rwa [map_mul,map_intCast]
  refine ⟨_,TraceColumn.norm_prime_to hp ha huv,?_⟩
  rw [absNorm,← Algebra.coe_norm_int,Rat.cast_intCast,Nat.cast_natAbs,Int.cast_abs]

variable {E B K : Type} [Field E] [NumberField E] [Field B] [NumberField B]
    [Field K] [NumberField K] [IsGalois ℚ K] [Algebra E B] {n m : ℕ}
    {M : Submodule (𝓞 L) (Fin n → L)} {N : Submodule (𝓞 L) (Fin m → L)}
    {r : Fin n → Fin m}
    {T : (Fin n → L) →ₗ[L] (Fin m → L)} {U : (Fin m → L) →ₗ[L] (Fin n → L)}
    {γ : B}

set_option maxHeartbeats 1500000 in
theorem block_norms (a : E →ₐ[ℚ] B) (ha : ∀ x, a x = algebraMap E B x)
    (τ : Fin n → B →ₐ[ℚ] K) (hi : Function.Injective τ) (φ : K →ₐ[ℚ] L)
    (hM : CyclicFrame (fun i => φ.comp (τ i)) M)
    {ν : Fin m → E →ₐ[ℚ] L} (hN : CyclicFrame ν N)
    (res : ∀ i k, r k = r i → (τ k).comp a = (τ i).comp a)
    (ht : ∀ v ∈ M, T v ∈ N) (hu : ∀ v ∈ N, U v ∈ M)
    (h : Block r (fun i => φ (τ i γ)) T U)
    (hp : p.Prime) (hg : TraceColumn.Generator E p γ) (i : Fin n) :
    PrimeNorm p (absNorm (T (Pi.single i 1) (r i))) ∧
    ∃ m : ℕ, ¬ p ∣ m ∧ PrimeNorm p (absNorm (U (Pi.single (r i) 1) i) *
      (((Ideal.map (integralLabel (φ.comp (τ i))) (differentIdeal (𝓞 E) (𝓞 B))).absNorm : ℝ) * m)) := by
  obtain ⟨d,b,hd,he,hb,m,hm,hn⟩ := hg.norm hp (φ.comp (τ i))
  have hr := row_integral hM hN ht i (r i) (h.row i)
  have hc := column_integral a ha τ hi φ hM
    (hu _ ((hN.primitive (r i) 1).mpr (Subring.one_mem _))) i
    (fun k hk => h.column k (r i) (mt (res i k) hk)) hd
  have hmul : T (Pi.single i 1) (r i) *
      (φ (τ i (d : B)) * U (Pi.single (r i) 1) i) = (b : L) := by
    rw [mul_left_comm,h.product,← map_mul,← map_mul,mul_comm (d : B),he,map_intCast,map_intCast]
  refine ⟨prime_norm_pair hp hb hr hc hmul,m,hm,?_⟩
  have hy := prime_norm_pair hp hb hc hr ((mul_comm _ _).trans hmul)
  rw [← hn]
  simpa only [absNorm,AlgHom.comp_apply,map_mul,Rat.cast_mul,abs_mul,
    mul_comm |(Algebra.norm ℚ (φ (τ i (d : B))) : ℝ)|] using hy

end Colmez.Rect
