import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicCriteria
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormGeometry

/-!
# Section degrees on compact Hermitian bases

A stable domain suffices for the harmonic case of Theorem 4.13.
Neither parallelism of the comoment nor any differential equation on
the Hermitian base form is used. Its metric supplies both the full
support measure and the continuity of the corrected trace.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance stableSecBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance stableSecBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance stableSecBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance stableSecMeasV : MeasurableSpace V := borel V
local instance stableSecMeasY : MeasurableSpace Y := borel Y
local instance stableSecBorelV : BorelSpace V := ⟨rfl⟩
local instance stableSecBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


local instance stableSecB : MeasurableSpace B := borel B
local instance stableSecS : MeasurableSpace S := borel S
local instance stableSecBB : BorelSpace B := ⟨rfl⟩
local instance stableSecBS : BorelSpace S := ⟨rfl⟩

open SmoothMorphism

namespace StableOperators
variable [PreconnectedSpace Y] (d : StableOperators g H θ θbar m)
  {ζ : Subfibrations.TwoForm B S}
  (ind : Induces g H (fun x => bilinear (Global.val Ω x)))
  (hζ : BaseCorrection (P := P) H m Ω ζ)
  (u : SmoothSection B V P.f)

local notation "A₀" => RealConnection.quotientPartial P H
local notation "D₀" => RealConnection.quotientDbar P H
local notation "e₀" => (fun s => fiberEquiv (verticalModel g (u.map s)))
local notation "W₀" => (fun x => bilinear (Global.val Ω x))
local notation "ζ₀" => (fun s a b => Global.val ζ s ![a,b])
local notation "K₀" => totalConnection P H θ θbar d.conjugate

include d ind hζ in
theorem section_trace {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B) (s : S) :
    let C := sectionComponents P u A₀ D₀ θ θbar fr e₀
    Frame.prime C s - Frame.doublePrime C s =
      contraction (fr s) (sectionForm u W₀ s - ζ₀ s) := by
  let a := d.degree
  let p := factors a.presentation d.conjugate Ω ζ ((d.corrected_iff ζ).mpr hζ)
    (verticalModel g) ind a.flat a.higgs
  let z := fun s => bilinear (Global.val ζ s)
  let dirs := fun s i => p.dir (u.map s) (fr s i)
  have h := section_compatible g u H W₀ A₀ D₀ θ θbar d.conjugate z p fr
  exact section_kahler g u H W₀ A₀ D₀ θ θbar fr e₀ dirs ζ₀ (RealConnection.inducesPartial P H)
    (RealConnection.inducesDbar P H) ind
    (fun t => fiberCoordinates_norm (verticalModel g (u.map t))) h
    (fun t j => p.curvature (u.map t) (fr t j)) (fun t j => by
      have q := p.coupling (u.map t) (fr t j)
      rw [shifted_unshift,shifted_unshift,u.right] at q
      exact q) s

variable [CompactSpace S] (ωS : Subfibrations.TwoForm B S)
    (hωS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (ho : SmoothTwo Ω) (hz : SmoothTwo ζ)

local notation "fr₀" => unitaryFrame ωS hωS
local notation "n₀" => Module.finrank ℂ B
local notation "C₀" => sectionComponents P u A₀ D₀ θ θbar fr₀ e₀
local notation "vol" => MetricTensor.volume (baseMetric ωS hωS) (Module.finBasis ℝ B) n₀
local notation "δ₀" => Bochner.wedgeDegree ωS hωS (sectionForm u W₀ - ζ₀)

include d ind hζ ho hz in
theorem degree_of_correction :
    (Sections.IsFlat u K₀ → δ₀ = 0) ∧
    (IsHiggsSection P u D₀ θ → 0 ≤ δ₀ ∧ (Sections.IsFlat u K₀ ↔ δ₀ = 0)) := by
  by_cases hn : 0 < n₀
  case neg =>
    have hn' := Nat.eq_zero_of_not_pos hn
    rw [Bochner.wedgeDegree_empty hn']
    exact ⟨fun _ => rfl,fun _ => ⟨le_rfl,fun _ => rfl,fun _ => flat_of_empty u K₀ hn'⟩⟩
  have h := d.section_trace ind hζ u fr₀
  have f := flat_iff_frame P u A₀ D₀ θ θbar fr₀ e₀
    (totalConnection_spec P H A₀ D₀ θ θbar d.conjugate
      (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H))
  let _ := (baseMetric ωS hωS).openPos (Module.finBasis ℝ B) n₀
  let _ := (baseMetric ωS hωS).locallyFinite (Module.finBasis ℝ B) n₀
  rw [wedgeDegree_eq_degree hωS hn, f,higgs_iff_frame P u A₀ D₀ θ θbar fr₀ e₀]
  constructor
  · intro hf
    have eq (s : S) : contraction (fr₀ s) (sectionForm u W₀ s - ζ₀ s) = 0 := by
      rw [← h s,sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => (hf s i).eq_energies
    unfold Bochner.degree
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => by
      change contraction (fr₀ s) (sectionForm u W₀ s - ζ₀ s) / _ = 0
      rw [eq,zero_div])
  intro hh
  have zero : Frame.doublePrime C₀ = 0 := funext ((Frame.double_zero_iff C₀).mpr hh)
  have hρ : Continuous (fun s => contraction (fr₀ s) (sectionForm u W₀ s - ζ₀ s)) :=
    continuous_corrected_trace g u H W₀ fr₀
      ((baseMetric ωS hωS).hermitian (fr := fr₀) (unitaryFrame_spec ωS hωS))
      (fun s => bilinear (Global.val ζ s)) ind (continuousForm_of_smooth ho)
      (fun s => bilinear_isAlt _) (fun s p q hp hq =>
        (continuousForm_of_smooth hz).eval (p := id) (v := p) (w := q) hp hq)
  have hp : Continuous (Frame.prime C₀) := by
    refine hρ.congr fun s => ?_
    simpa only [zero,Pi.zero_apply,sub_zero] using (h s).symm
  have hq : Continuous (Frame.doublePrime C₀) := by rw [zero]; exact continuous_const
  have e : (∫ s, Frame.prime C₀ s ∂vol) - (∫ s, Frame.doublePrime C₀ s ∂vol) =
      (n₀ : ℝ) * Bochner.degree vol fr₀ (sectionForm u W₀ - ζ₀) :=
    Frame.integrate_degree vol C₀ hn _ hp hq h
  exact (Frame.degree_criterion hn hp e).2 hh

end StableOperators

namespace StableOperators

variable [ConnectedSpace Y] (d : StableOperators g H θ θbar m)
  (ind : Induces g H (fun x => bilinear (Global.val Ω x)))
  (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)

include d ind ho hc in
theorem correction :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ BaseCorrection (P := P) H m Ω ζ := by
  have law := (relativeLaw_iff ind).mp d.degree.vertical
  have orth : ∀ x v w, Global.D (B × V) B P.f x w = 0 →
      Global.val Ω x ![H.lift x v,w] = 0 := fun x v w hw => ind.orthogonal x v ⟨w,hw⟩
  obtain ⟨ζ,⟨hs,h⟩,_⟩ := bundle_minimal_of_comoment d.degree.action.represents law ho hc orth
  have e := (d.corrected_iff ζ).mp h
  exact ⟨ζ,⟨hs,e⟩,fun η hη => hη.2.unique e⟩

include d ind ho hc in
/-- Theorem 4.13 for harmonic data, in all dimensions. -/
theorem degree_criterion [CompactSpace S] (ωS : Subfibrations.TwoForm B S)
    (hωS : Subfibrations.Hermitian (baseComplex B S) ωS) :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ BaseCorrection (P := P) H m Ω ζ ∧
      ∀ u : SmoothSection B V P.f,
        let δ := Bochner.wedgeDegree ωS hωS (sectionForm u (fun x => bilinear (Global.val Ω x)) -
          (fun s a b => Global.val ζ s ![a,b]))
        let K := totalConnection P H θ θbar d.conjugate
        (Sections.IsFlat u K → δ = 0) ∧
        (IsHiggsSection P u (RealConnection.quotientDbar P H) θ →
          0 ≤ δ ∧ (Sections.IsFlat u K ↔ δ = 0)) := by
  obtain ⟨ζ,⟨hs,h⟩,_⟩ := d.correction ind ho hc
  exact ⟨ζ,⟨hs,h,fun u => d.degree_of_correction ind h u ωS hωS ho hs⟩,fun η hη => hη.2.1.unique h⟩

end StableOperators

end NonlinearBKNMorphism.Graphs.Hamiltonian
