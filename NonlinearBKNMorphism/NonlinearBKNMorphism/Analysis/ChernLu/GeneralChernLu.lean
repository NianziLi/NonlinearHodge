import NonlinearBKNMorphism.Analysis.ChernLu.GeneralSchwarz
import NonlinearBKNMorphism.Analysis.ChernLu.SuspensionForm

/-! # The relative Chern–Lu identity of Lemma 3.16

The descended form vanishes on horizontal vectors. The matrix of the
cotangent curvature and the fiber curvature below are evaluated
in canonical normal holomorphic frames. The fiber term uses the convention
that `FiberFrame.curvature` denotes the negative of twice the curvature
pairing. The base and fiber forms may both be Hermitian.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff
universe u v w

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

variable (H : RealConnection B V f) (C : A.Charts B V) (hH : A.Parallel H)
    (u : Suspension.HolomorphicSections B V f)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

variable [ContinuousConstSMul Γ P.carrier] (hi : Isometric Γ Y η)

/-- The conclusions are stated for the genuine vertical differential and
the two-form obtained by descent from the fiber. -/
structure RelativeIdentity (hH : A.Parallel H) (hi : Isometric Γ Y η) : Prop where
  smooth : Subfibrations.SmoothTwo (totalForm A η (B := B) (V := V))
  type : Subfibrations.TypeEleven (baseComplex (B × V) X)
    (totalForm A η (B := B) (V := V))
  horizontal : ∀ x (b : B) (v : B × V),
    val (totalForm A η (B := B) (V := V)) x ![H.lift x b,v] = 0
  holomorphic : ∀ (p : P.carrier) (j : Index B),
    ∀ᶠ z in 𝓝 (chartAt B (A.π p) (A.π p)),
      DifferentiableAt ℂ
        (coefficients A u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) (A.π p) p j) z
  coefficient : ∀ (p : P.carrier) (j : Index B),
    coefficients A u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη)
        (A.π p) p j (chartAt B (A.π p) (A.π p)) =
      unitary η hη (onFiber A u p) (A.column H u.val p (unitaryFrame Ω hΩ (A.π p) j))
  laplacian : ∀ s : S,
    let a := metricAtlas A H C u Ω hΩ η hη hH hi
    Schwarz.laplacian (unitaryFrame Ω hΩ) (Schwarz.energy a.v) s =
      2 * a.grad s +
      (∑ j, (inner ℂ (a.v s j) (∑ k,
        BaseFrame.cotangent Ω hΩ (canonicalBase Ω hΩ) s j k • a.v s k)).re) +
      ∑ i, ∑ j, FiberFrame.curvature η hη (canonicalFiber η hη)
        (onFiber A u (A.onto s).choose) (a.v s i) (a.v s j)
  pullback : ∀ p : P.carrier, ∀ b c : B,
    sectionTwo A u η (A.π p) b c =
      val η (onFiber A u p) ![A.column H u.val p b, A.column H u.val p c]
  semipositive : ∀ s : S, ∀ b : B, 0 ≤ sectionTwo A u η s b (I • b)
  trace : sectionEnergy A u Ω hΩ η = Schwarz.energy (metricAtlas A H C u Ω hΩ η hη hH hi).v
  parallel : (∀ p : P.carrier, ∀ b : B, A.column H u.val p b = 0) ↔ IsFlat u.val H

include C hH hη hi in
/-- In a product chart the vertical part of the derivative gives the
whole pullback, including the mixed evaluations. -/
theorem section_pairing (p : P.carrier) (b c : B) :
    sectionTwo A u η (A.π p) b c =
      val η (onFiber A u p) ![A.column H u.val p b,A.column H u.val p c] := by
  let x := u.val.map (A.π p)
  have hx : f x = A.π p := u.val.right (A.π p)
  have hp := read_hol A C p x hx
  have e (w : B) :
      D (B × V) Y.model (A.read p) x (D B (B × V) u.val.map (A.π p) w) =
        A.column H u.val p w := by
    rw [real_derivative hp, real_derivative (u.property _),
      ← sheet_derivative A H C hH u p w]
    exact (DFunLike.congr_fun (mfderiv_comp (A.π p)
      (f := u.val.map) hp (u.property _)) w).symm
  refine (val_pull u.val.map (totalForm A η (B := B) (V := V)) (A.π p) b c).trans ?_
  refine (totalForm_read A H C η hη hi p x hx _ _).trans ?_
  rw [e,e]
  rfl

include hH hi in
theorem relativeIdentity : RelativeIdentity A H C u Ω hΩ η hη hH hi := by
  refine ⟨total_smooth A H C η hη hi, total_type A H C η hη hi,
    total_horizontal A H C hH η hη hi, ?_, ?_, ?_, section_pairing A H C hH u η hη hi,
    ?_, sectionEnergy_eq A H C hH u Ω hΩ η hη hi, ?_⟩
  · intro p j
    have h := (localData A u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη)
      C (A.π p) p rfl).sectionHol j
    exact (h.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)
  · intro p j
    exact coefficients_lift A H C hH u Ω hΩ η hη (canonicalBase Ω hΩ)
      (canonicalFiber η hη) (A.π p) p rfl j
  · intro s a
    rw [a.laplacian]
    have hf : a.fiber s = FiberFrame.curvature η hη (canonicalFiber η hη)
        (onFiber A u (A.onto s).choose) :=
      sectionAtlas_curvature A H C u Ω hΩ η hη (canonicalBase Ω hΩ) (canonicalFiber η hη) hH hi s
    rw [hf]
    rfl
  · intro s b
    obtain ⟨p,rfl⟩ := A.onto s
    rw [section_pairing A H C hH u η hη hi, A.column_linear H C hH u p I b,
      ← unitary_norm η hη]
    exact sq_nonneg _
  · constructor
    · intro hz
      apply flat_of_columns A H C hH u
      intro s
      obtain ⟨p,hp⟩ := A.onto s
      exact ⟨p,hp,hz p⟩
    · intro h p b
      change mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) (u.val.map (A.π p))
        (realDerivative u.val H (A.π p) b).val = 0
      rw [h (A.π p)]
      exact map_zero _

namespace General.Representation

attribute [local instance] quotientUnderlying

variable {K : PointedBase.{u}} (L : Representation K)
    (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η)

include hp in
/-- Lemma 3.16 for the associated quotient of any holomorphic isometric
monodromy representation, with no compactness or closedness assumption. -/
theorem quotient_chern_lu (u : SectionsOf L) :
    letI : Nonempty L.Y.carrier :=
      ⟨L.coord (General.Representation.D K) (PathCover.origin K) (u.val.map K.s₀.as)⟩
    RelativeIdentity (suspension L) (L.realConnection (General.Representation.D K)
      (PathCover.surjective K)) (holCharts L) u Ω hΩ η hη (isParallel L) (isometric L hp) ∧
    (IsFlat u.val (L.realConnection (General.Representation.D K) (PathCover.surjective K)) ↔
      ∀ p : PathCover K,
        ((suspension L).holomorphicEquiv (holCharts L) u).val p =
        ((suspension L).holomorphicEquiv (holCharts L) u).val (PathCover.origin K)) := by
  let : Nonempty L.Y.carrier :=
    ⟨L.coord (General.Representation.D K) (PathCover.origin K) (u.val.map K.s₀.as)⟩
  exact ⟨relativeIdentity (suspension L) (L.realConnection (General.Representation.D K)
      (PathCover.surjective K)) (holCharts L) (isParallel L) u Ω hΩ η hη (isometric L hp),
    (suspension L).flat_iff_constant _ (holCharts L) (isParallel L) u (PathCover.origin K)⟩

end General.Representation
end NonlinearBKNMorphism.ChernLu.Normal
