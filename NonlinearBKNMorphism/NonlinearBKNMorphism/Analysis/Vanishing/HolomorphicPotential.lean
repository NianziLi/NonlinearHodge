import NonlinearBKNMorphism.Analysis.Vanishing.PotentialSection
import NonlinearBKNMorphism.Geometry.Graphs.PreferredCover
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# The potential theorem for a holomorphic projection

Recover the quotient operator from the orthogonal connection and prove
that it gives the original complex structure. Consequently, for an
ordinary holomorphic family, there is no extra atlas, operator, lift,
or smoothness assumption on the holomorphic section.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.PotentialSection

open Bochner Coupling.Global Sections Graphs.Hamiltonian Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open scoped Manifold ContDiff Topology

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {d : QuotientDbar P}
  {φ : X → ℝ} {Ω : Subfibrations.TwoForm B S}
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

/-- An orthogonal lift for a positive vertical restriction recovers the
given total complex structure whenever the form has type (1,1). -/
theorem exists_operator (J : Graphs.TotalJ P) {W : Subfibrations.TwoForm (B × V) X}
    (hs : Subfibrations.SmoothTwo W) (hp : SymplecticLift.Positive P W)
    (ht : ∀ x (v w : B × V), val W x ![J.endomorphism x v,J.endomorphism x w] =
      val W x ![v,w]) : ∃ d : QuotientDbar P, Graphs.dolbeaultJ P d = J := by
  obtain ⟨H,hH⟩ := SymplecticLift.exists_connection hp hs
  refine ⟨RealConnection.quotientDbar P H, ?_⟩
  rw [← Graphs.inducedJ_eq_dolbeault H _ (RealConnection.inducesDbar P H)]
  have h (x : X) (b : B) : J.J x (H.lift x b) = H.lift x (Complex.I • b) := by
    let k : verticalSpace B V P.f x := ⟨J.J x (H.lift x b) - H.lift x (Complex.I • b), by
      change bundleD (B := B) (V := V) P.f x _ = 0
      rw [map_sub, J.base, H.right, H.right, sub_self]⟩
    have hz : val W x ![k.val,(P.J x k).val] = 0 := by
      change bilinear (val W x)
        (J.J x (H.lift x b) - H.lift x (Complex.I • b)) (P.J x k).val = 0
      have h' (a : B) (v : verticalSpace B V P.f x) :
          bilinear (val W x) (H.lift x a) v.val = 0 := hH x a v
      erw [map_sub, LinearMap.sub_apply, h', sub_zero, ← J.vertical x k]
      exact (ht x (H.lift x b) k.val).trans (hH x b k)
    have hk : k = 0 := by
      by_contra hn
      exact (hp x k hn).ne' hz
    exact sub_eq_zero.mp (congrArg Subtype.val hk)
  have he : J.J = (Graphs.inducedJ P H).J :=
    funext fun x => LinearMap.ext (Graphs.inducedJ_unique P H J h x)
  suffices ∀ A K : Graphs.TotalJ P, A.J = K.J → A = K from this _ _ he.symm
  rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ e
  cases e
  rfl

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [IsManifold 𝓘(ℂ,B × V) 1 X]

local instance : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V

/-- The classical complex Hessian on an actual complex total space. -/
def complexHessian (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedSpace ℂ Q]
    [IsScalarTower ℝ ℂ Q] {T : Type*} [TopologicalSpace T] [ChartedSpace Q T] (ψ : T → ℝ) :
    Subfibrations.TwoForm Q T := fun x => (1/2 : ℝ) • val (Subfibrations.ddc Q ψ) x

local notation "ωX" => complexHessian (B × V) φ
local notation "WX" => (fun x => bilinear (val ωX x))
local notation "frΩ" => unitaryFrame Ω hΩ
local notation "IB" => 𝓘(ℂ,B)
local notation "IX" => 𝓘(ℂ,B × V)

variable (hφ : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ φ)
    (hf : MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) P.f)
    (hv : ∀ x (v : verticalSpace B V P.f x), (P.J x v).val =
      Complex.I • (show B × V from v.val))

include hφ in
/-- Identification in the original holomorphic atlas. -/
theorem form_of_realizes (hd : RealizesDbar P d) : form P d φ = ωX := by
  have hC := Graphs.preferredCover_smooth (Graphs.dolbeaultJ P d) hd
  have he : (Graphs.dolbeaultJ P d).endomorphism =
      (show X → B × V →ₗ[ℝ] B × V from (Subfibrations.complexJ (B × V) X).J) :=
    funext fun x => LinearMap.ext (hd x)
  have h : PrimitiveOf (potentialOne (Graphs.dolbeaultJ P d).endomorphism φ)
      (potentialForm (Graphs.dolbeaultJ P d).endomorphism φ) := potentialOne_primitive hC hφ
  rw [he] at h
  unfold form
  rw [he]
  exact funext (primitive_ddc h hφ)

include hf hv hφ in
theorem holomorphic_operator (hp : SymplecticLift.Positive P ωX) :
    ∃ d : QuotientDbar P, RealizesDbar P d := by
  let J := Graphs.holomorphicJ P hf hv
  have hC := Graphs.preferredCover_smooth J (fun _ _ => rfl)
  have he : potentialForm J.endomorphism φ = ωX :=
    funext (primitive_ddc (potentialOne_primitive hC hφ) hφ)
  rw [← he] at hp
  obtain ⟨d,hd⟩ := exists_operator J (potentialForm_exact hC hφ).smooth hp
    (potentialForm_compat hC hφ)
  refine ⟨d, fun x v => ?_⟩
  change (Graphs.dolbeaultJ P d).endomorphism x v = _
  rw [hd]
  rfl

/-- The real smooth section associated to an ordinary holomorphic right inverse. -/
def ofHolomorphic (P : ComplexFiberBundleOver B V X S Y) (u : S → X)
    (hu : MDifferentiable IB IX u) (hr : ∀ s, P.f (u s) = s) : SmoothSection B V P.f :=
  ⟨u, Subfibrations.smooth_of_complex (Subfibrations.holomorphic_smooth hu), hr⟩

variable [CompactSpace S] [ConnectedSpace S]

include hf hv hφ in
/-- Theorem 1.2(i) on actual complex manifolds, with ordinary holomorphic
maps and the usual i∂∂̄φ in the preferred charts. -/
theorem holomorphic_vanishing (hp : SymplecticLift.Positive P ωX) :
    ∃ (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f),
      Induces g H WX ∧ PreservesFiberForm g H ∧
      (∀ (u : S → X) (hu : MDifferentiable IB IX u) (hr : ∀ s, P.f (u s) = s),
        (∀ s, hermitianLaplacian hΩ (φ ∘ u) s =
          partialSq g (ofHolomorphic P u hu hr) H (frΩ s) s +
            horizontalTrace (P := P) H WX frΩ (u s)) ∧
        ((∀ s, 0 ≤ horizontalTrace (P := P) H WX frΩ (u s)) →
          (∃ a, ∀ s, φ (u s) = a) ∧ IsFlat (ofHolomorphic P u hu hr) H ∧
          Set.range u ⊆ (horizontalTrace (P := P) H WX frΩ) ⁻¹' {0})) ∧
      (∀ u : SmoothSection B V P.f, IsFlat u H → MDifferentiable IB IX u.map) ∧
      ((∀ x, 0 < horizontalTrace (P := P) H WX frΩ x) →
        ¬ ∃ u : S → X, MDifferentiable IB IX u ∧ ∀ s, P.f (u s) = s) := by
  obtain ⟨d,hd⟩ := holomorphic_operator hφ hf hv hp
  have hC := Graphs.preferredCover_smooth (Graphs.dolbeaultJ P d) hd
  have he := form_of_realizes hφ hd
  rw [← he] at hp ⊢
  obtain ⟨g,H,hW,hP,hs,hh,hn⟩ := vanishing hΩ hC hφ hp
  refine ⟨g,H,hW,hP,?_,?_,?_⟩
  · intro u hu hr
    let U := ofHolomorphic P u hu hr
    exact hs U ((dbar_zero_iff_holomorphic P U d hd).mpr hu)
  · intro u hu
    exact (dbar_zero_iff_holomorphic P u d hd).mp (hh u hu)
  · rintro hq ⟨u,hu,hr⟩
    let U := ofHolomorphic P u hu hr
    exact hn hq ⟨U,(dbar_zero_iff_holomorphic P U d hd).mpr hu⟩

end NonlinearBKNMorphism.Vanishing.PotentialSection
