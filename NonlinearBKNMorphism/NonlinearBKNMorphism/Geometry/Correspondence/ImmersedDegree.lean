import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedPotentials

/-!
# Combined degree of a compact immersed family

The source frame is used for the combined degree, while the horizontal
Stokes argument uses the smaller frame on the base. The source volume
in the degree is allowed to differ from the one in the horizontal atlas.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open MeasureTheory
noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}


namespace ImmersedFamily

variable {θ : HiggsTensor P} {H : Horizontal P}
    {m : (x : X) → Hermitian _ (P.J x)}
    {e : (x : X) → Hermitian.Model (m x) (firstDim P x)}
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (F : ImmersedFamily I D T) (d : FactorData I θ H m e Ω ζ L)
    {a n : ℕ}

local notation "J" => F.jet θ H e


def pair (x : T) (v : D) : LiftPair (F.Space x) (RealT B V (F.u x)) where
  V := (H.unshift I θ).lift (F.u x) (F.π x v)
  W := (H.unshift I θ).lift (F.u x) (Complex.I • F.π x v)
  ι := F.inclusion e x
  «ω» := Ω (F.u x)
  alt := d.alt _
  res y z := by
    obtain ⟨b,rfl⟩ := (e (F.u x)).toEuclidean.surjective y
    obtain ⟨c,rfl⟩ := (e (F.u x)).toEuclidean.surjective z
    rw [F.iota_coord, F.iota_coord, Hermitian.Model.isometric, d.res]
  left y := d.orth _ _ ((e (F.u x)).toEuclidean.symm y)
  right y := d.orth _ _ ((e (F.u x)).toEuclidean.symm y)

theorem pull (x : T) (v : D) :
    (F.pair d x v).pull (((J) x).op.p v) (((J) x).op.q v) =
      Ω (F.u x) (F.du x v) (F.du x (Complex.I • v)) := by
  unfold LiftPair.pull
  rw [RelativeJet.real_part,
    show Complex.I • (((J) x).op.p v - ((J) x).op.q v) = ((J) x).A (Complex.I • v) from
      TypeParts.rotate _ _]
  simp only [pair, F.iota_A, map_smul (F.π x), add_sub_cancel]

variable (f : T → Module.Basis (Fin n) ℂ D)

local notation "C" => Frame.sampled (fun x => RelativeJet.op ((J) x)) f
local notation "F₀" => (fun x => RelativeJet.tangent ((J) x))
local notation "N" => Frame.normal (C) (F₀)

/-- The direct pullback to Σ and the three corrections of Definition
5.22, evaluated on a source frame. -/
def density (θ : HiggsTensor P) (H : Horizontal P)
    (e : (x : X) → Hermitian.Model (m x) (firstDim P x))
    (Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (x : T) : ℝ :=
  ∑ i, (Ω (F.u x) (F.du x (f x i)) (F.du x (Complex.I • f x i)) -
    ζ (P.f (F.u x)) (F.π x (f x i)) (Complex.I • F.π x (f x i)) +
    (((F.jet θ H e x).op.atVector (f x i)).correction (F.jet θ H e x).tangent))

variable [MeasurableSpace T] (μ : Measure T)

def degree (θ : HiggsTensor P) (H : Horizontal P)
    (e : (x : X) → Hermitian.Model (m x) (firstDim P x))
    (Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) : ℝ :=
  ∫ x, F.density f θ H e Ω ζ x / n ∂μ

local notation "Z" => (fun x j =>
  ζ (P.f (F.u x)) (F.π x (f x j)) (Complex.I • F.π x (f x j)))
local notation "U" => (fun x j => F.pair d x (f x j))

theorem degree_eq : F.degree f μ θ H e Ω ζ = Frame.combinedDegree (C) (F₀) (U) (Z) μ := by
  unfold degree Frame.combinedDegree
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  apply congrArg (· / (n : ℝ))
  simp only [density, Frame.density, Frame.sampled, Frame.Operators.atVector, F.pull d]

omit [MeasurableSpace T] in
theorem flat_frame : F.IsFlat H ↔ Frame.Flat (N) := by
  rw [F.flat_iff θ H e]
  exact forall_congr' fun x => ((J) x).flat_frame (f x)

omit [MeasurableSpace T] in
theorem higgs_frame : F.IsHiggs θ ↔ Frame.Higgs (N) := by
  rw [F.higgs_iff θ H e]
  exact forall_congr' fun x => ((J) x).higgs_frame (f x)

variable [CompactSpace T] [OpensMeasurableSpace T]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

include d in
/-- The combined degree criterion uses the normal operators along a
source frame. It only needs continuity of the two scalar densities. -/
theorem degree_criterion (hn : 0 < n) (hp : Continuous (Frame.prime (N)))
    (hq : Continuous (Frame.doublePrime (N))) :
    ((∫ x, Frame.prime (N) x ∂μ) - (∫ x, Frame.doublePrime (N) x ∂μ) =
      (n : ℝ) * F.degree f μ θ H e Ω ζ) ∧
    (F.IsFlat H → F.degree f μ θ H e Ω ζ = 0) ∧
    (F.IsHiggs θ → 0 ≤ F.degree f μ θ H e Ω ζ ∧
      (F.IsFlat H ↔ F.degree f μ θ H e Ω ζ = 0)) := by
  rw [F.degree_eq d, F.flat_frame (θ := θ) (e := e) f, F.higgs_frame (H := H) (e := e) f]
  exact Frame.compact_degree (C) (F₀) (fun x j => d.dir (F.u x) (F.π x (f x j))) (U) (Z)
    μ hn (F.compatible d (fun x j => f x j) _ (fun _ _ => rfl))
    (fun x j => d.coupling _ _) (fun x j => d.curvature _ _) hp hq

variable [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ D] [FiniteDimensional ℂ D]
    {ν : Measure D} {σ : Measure T} [Measure.IsAddHaarMeasure ν]
    {A : VolumeAtlas σ ν} {b : T → Module.Basis (Fin a) ℂ B}
    {k : ℕ} {g : HorizontalBalance (n := a) A B k
      (fun x j => (F.jet θ H e x).horizontal (b x j))
      (fun x j => (F.jet θ H e x).horizontal (Complex.I • b x j))}

/-- Theorem 1.11 in the submersion case with Hamiltonian tests on the
ambient bundle and a horizontal volume atlas on the source. -/
theorem correspondence (p : F.Potentials d b g)
    (hn : 0 < n) (hp : Continuous (Frame.prime (N))) (hq : Continuous (Frame.doublePrime (N))) :
    (F.IsFlat H → F.degree f μ θ H e Ω ζ = 0 ∧ F.IsHiggs θ) ∧
    (F.IsHiggs θ → 0 ≤ F.degree f μ θ H e Ω ζ ∧
      (F.IsFlat H ↔ F.degree f μ θ H e Ω ζ = 0)) := by
  have h := F.degree_criterion d f μ hn hp hq
  exact ⟨fun flat => ⟨h.2.1 flat, p.flat_to_higgs flat⟩, h.2.2⟩

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
