import NonlinearBKNMorphism.Analysis.ChernLu.SymmetricFactors
import NonlinearBKNMorphism.Analysis.ChernLu.FlatRank
import NonlinearBKNMorphism.Analysis.ChernLu.PeriodToledo

/-!
# The infinitesimal Toledo character from the symmetric pair

The invariant symmetric form restricts to the given Riemannian metric
on the orthogonal complement of the isotropy algebra. Pairing against
its central complex-structure element gives the Toledo functional.
Its bracket formula follows from invariance and the type of the
Kähler form. The scale allows an integral multiple of this functional.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Coupling.Global Coupling.Associated
open scoped Manifold ContDiff Topology

variable {G E Y V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace Y] [ChartedSpace V Y]

/-- The homogeneous quotient equipped with an invariant symmetric form
on its Lie algebra. The kernel of the derivative of π is the isotropy
algebra. The invariant form may have a separate scale on each factor. -/
structure HermitianQuotient (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    (η : Subfibrations.TwoForm V Y) where
  π : G → Y
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ π
  localLift : ∀ y, ∃ σ : Y → G, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ y ∧ π ∘ σ =ᶠ[𝓝 y] id
  invariant : ∀ a : G, ∃ L : Y → Y, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ L ∧
    (∀ b, π (a * b) = L (π b)) ∧
    ∀ y v w, val η (L y) ![D V V L y v,D V V L y w] = val η y ![v,w]
  B : E →L[ℝ] E →L[ℝ] ℝ
  symmetric : ∀ a b, B a b = B b a
  adInvariant : ∀ a b c, B (commutator G a b) c = B a (commutator G b c)
  metric : ∀ a, (∀ u, D E V π 1 u = 0 → B a u = 0) →
    ∀ b, B a b = val η (π 1) ![D E V π 1 a,Complex.I • D E V π 1 b]
  Z : E
  isotropy : D E V π 1 Z = 0
  central : ∀ u, D E V π 1 u = 0 → commutator G u Z = 0
  complex : ∀ a, D E V π 1 (commutator G Z a) = Complex.I • D E V π 1 a

namespace HermitianQuotient

variable {η : Subfibrations.TwoForm V Y} (P : HermitianQuotient G E η)
    (hη : Subfibrations.Hermitian (baseComplex V Y) η)

theorem horizontal (a u : E) (hu : D E V P.π 1 u = 0) :
    P.B (commutator G P.Z a) u = 0 := by
  rw [P.adInvariant,P.symmetric,P.adInvariant,P.central u hu,map_zero]

include hη in
theorem bracket (a b : E) :
    P.B P.Z (commutator G a b) = val η (P.π 1) ![D E V P.π 1 a,D E V P.π 1 b] := by
  rw [← P.adInvariant,P.metric _ (P.horizontal a),P.complex]
  exact hη.2.1 _ _ _

theorem vanishes (a b : E) (hb : D E V P.π 1 b = 0) :
    P.B P.Z (commutator G a b) = 0 := by
  rw [P.symmetric,P.adInvariant,P.central b hb,map_zero]

def character (hη : Subfibrations.Hermitian (baseComplex V Y) η) (q : ℝ) (hq : 0 < q) :
    ToledoCharacter G E η where
  π := P.π
  smooth := P.smooth
  invariant := P.invariant
  localLift := P.localLift
  χ := q • P.B P.Z
  q := q
  positive := hq
  normalized a b := by
    rw [smul_apply,smul_eq_mul,P.bracket hη]

theorem character_apply (q : ℝ) (hq : 0 < q) (v : E) :
    (P.character hη q hq).χ v = q * P.B P.Z v := rfl

end HermitianQuotient
end NonlinearBKNMorphism.ChernLu.Normal

end

/-!
# The rank bound with normalized irreducible symmetric factors

The rank is the maximal real dimension of a flat tangent space.
The bound includes a zero-dimensional target and applies to the
period genus of the original base, in any one-dimensional complex model.
-/

noncomputable section

open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace NonlinearBKNMorphism.ChernLu.Normal

open Bochner Schwarz NonlinearHodge.PaperGeometry
open scoped InnerProductSpace Manifold Topology ContDiff

section Rank

attribute [local instance] InnerProductSpace.complexToReal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] {T : KahlerTensor U} {C : SymmetricCurvature T}

namespace SymmetricCurvature

theorem Standard.cartan (h : C.Standard) : Nonempty (C.CartanFrame C.rank) := by
  obtain ⟨r,⟨A⟩⟩ := h.frame
  rw [A.rank_eq]
  exact ⟨A⟩

theorem Standard.estimate (h : C.Standard) (v : U) :
    ‖v‖ ^ 4 ≤ (2 * C.rank : ℝ) * T.K v v := by
  obtain ⟨r,⟨A⟩⟩ := h.frame
  rw [A.rank_eq]
  by_cases hr : r = 0
  · subst r
    obtain ⟨t,ht⟩ := A.maximal v (fun i => Fin.elim0 i)
    simp [ht]
  · have hp := Nat.pos_of_ne_zero hr
    have he := A.pinching hp v
    rw [one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm] at he
    exact he

theorem Standard.pinching (h : C.Standard) (v : U) :
    1 / (2 * C.rank : ℝ) * ‖v‖ ^ 4 ≤ T.K v v := by
  by_cases hr : C.rank = 0
  · have hn : 0 ≤ C.H v := h.nonpositive _ _
    rw [C.H_eq] at hn
    simp only [hr,Nat.cast_zero,mul_zero,div_zero,zero_mul]
    linarith
  obtain ⟨A⟩ := h.cartan
  exact A.pinching (Nat.pos_of_ne_zero hr) v

end SymmetricCurvature

theorem sectional_of_standard {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (η : Subfibrations.TwoForm B S) (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hd : Subfibrations.ClosedTwo η) (hs : C.Standard) (hm : HomogeneousModel η hη hd T) :
    sectionalBound η hη (1 / (2 * C.rank)) := by
  intro y v
  obtain ⟨J,hJ⟩ := hm y
  have h := hs.pinching (J v)
  rw [J.norm_map] at h
  rw [curvature_identity η hη hd,hJ]
  linarith

end Rank

namespace General.Representation

universe u
attribute [local instance] quotientUnderlying

variable {K : PointedBase.{u}} (L : Representation K)
    [CompactSpace K.S.carrier]
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]

local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

variable (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    (hn : Module.finrank ℂ K.S.model = 1)
    (hK : ∀ s, gaussian Ω hΩ s = -1)
    {g : ℕ} (hg : HasGenus K.S.carrier g) (h2 : 2 ≤ g)

variable [ContractibleSpace L.Y.carrier]
    (φ : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    {T : KahlerTensor U} {C : SymmetricCurvature T}

include hp hK hg h2 hn in
theorem standard_toledo (hs : C.Standard) (hm : HomogeneousModel η hη hd T)
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model L.Y.model φ.val p) :
    |toledoInvariant L Ω hΩ η| ≤ C.rank * (2 * (g : ℝ) - 2) := by
  by_cases hr : C.rank = 0
  · rw [hr,Nat.cast_zero,zero_mul]
    by_contra! ht
    have hg' : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    let r := |toledoInvariant L Ω hΩ η| / (2 * (g : ℝ))
    have hp' : 0 < r := div_pos ht (by positivity)
    have hc : sectionalBound η hη (1 / (2 * r)) := by
      intro y v
      obtain ⟨J,hJ⟩ := hm y
      have he := hs.estimate (J v)
      rw [hr,Nat.cast_zero,mul_zero,zero_mul,J.norm_map] at he
      have hn' : 0 ≤ C.H (J v) := hs.nonpositive _ _
      rw [C.H_eq] at hn'
      rw [curvature_identity η hη hd,hJ]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 1 / (2 * r) by positivity) he]
    have hb := toledo_rank L Ω hΩ η hη hp hd hn hK
      (Curve.degree_from_genus Ω hΩ hn hg h2) φ hp' hc hφ
    have he : r * (2 * (g : ℝ)) = |toledoInvariant L Ω hΩ η| :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  exact toledo_rank L Ω hΩ η hη hp hd hn hK
    (Curve.degree_from_genus Ω hΩ hn hg h2) φ (r := C.rank)
    (by exact_mod_cast Nat.pos_of_ne_zero hr)
    (sectional_of_standard η hη hd hs hm) hφ

include hp hK hg h2 hn in
theorem standard_character_toledo (hs : C.Standard) (hm : HomogeneousModel η hη hd T)
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model L.Y.model φ.val p)
    {G Z : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z G]
    [LieGroup 𝓘(ℝ,Z) ∞ G] [FiniteDimensional ℝ Z]
    (H : ToledoCharacter G Z η) (u : SmoothSections L) :
    |characterDegree L Ω hΩ η H u / H.q| ≤ C.rank * (2 * (g : ℝ) - 2) := by
  rw [character_toledo L Ω hΩ η hη hp hd H u hn]
  exact standard_toledo L Ω hΩ η hη hp hd hn hK hg h2 φ hs hm hφ

include hp hK hg h2 hn in
/-- Pairing the central element of the isotropy algebra against the
invariant form supplies the connection directly on the path quotient. -/
theorem central_toledo (hs : C.Standard) (hm : HomogeneousModel η hη hd T)
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model L.Y.model φ.val p)
    {G Z : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z G]
    [LieGroup 𝓘(ℝ,Z) ∞ G] [FiniteDimensional ℝ Z]
    (P : HermitianQuotient G Z η) (q : ℝ) (hq : 0 < q) (u : SmoothSections L) :
    |characterDegree L Ω hΩ η (P.character hη q hq) u / q| ≤ C.rank * (2 * (g : ℝ) - 2) :=
  standard_character_toledo L Ω hΩ η hη hp hd hn hK hg h2 φ hs hm hφ
    (P.character hη q hq) u

end General.Representation
end NonlinearBKNMorphism.ChernLu.Normal
