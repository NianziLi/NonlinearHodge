import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedAnomaly
import NonlinearBKNMorphism.Geometry.Correspondence.GraphVolume

/-!
# Relative volume and the orthogonal lifts of a sub-fibration

In adapted charts the source volume is obtained from a balanced base
and the symplectic volume of the immersed fibers. Closedness is checked
on the original form. Orthogonality of the normal lift identifies it
with the lift computed from the vertical restriction of the pullback.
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
open Coupling.Global
open scoped Topology

variable {θ : HiggsTensor P} {H : Horizontal P}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    {e : (x : X) → Graphs.Hermitian.Model (m x) (firstDim P x)}
    {Ω : Subfibrations.TwoForm (B × V) X}
    {ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (F : ImmersedFamily I D T)
    (d : FactorData I θ H m e (fun y => Hamiltonian.bilinear (Global.val Ω y)) ζ L)

local notation "J" => F.jet θ H e
local notation "N" => (fun x => RelativeJet.horizontal ((J) x))

include d in
theorem orthogonal (x : T) (r : B) (v : D) (hv : F.π x v = 0) :
    Global.val (pullTwo D F.u Ω) x ![(N) x r,v] = 0 := by
  rw [val_pull]
  let z := F.u x
  let C := (H.unshift I θ)
  let a := F.derivative C x ((N) x r)
  let b := F.derivative C x v
  have ha : F.du x ((N) x r) = C.lift z r + a.val := by
    have he : F.π x ((N) x r) = r := ((J) x).horizontal_proj r
    unfold a
    rw [F.derivative_val, he, add_sub_cancel]
  have hb : F.du x v = b.val := (F.vertical_val C x v hv).symm
  have hs : (e z).toEuclidean b ∈ ((J) x).tangent :=
    (((J) x).tangent_iff _).mpr ⟨v,hv,rfl⟩
  have ht : (e z).toEuclidean a ∈ ((J) x).tangentᗮ := ((J) x).horizontal_mem _
  have hz := (Submodule.mem_orthogonal' _ _).mp ht _ hs
  let χ : RealT B V z →ₗ[ℝ] RealT B V z →ₗ[ℝ] ℝ :=
    Hamiltonian.bilinear (Global.val Ω z)
  have hu : χ (C.lift z r) b.val = 0 := d.orth _ _ _
  have hr : χ a.val b.val = ((m z).form a b).im := d.res _ _ _
  change χ (F.du x ((N) x r)) (F.du x v) = 0
  rw [ha, hb, map_add, LinearMap.add_apply, hu, zero_add, hr, ← (e z).isometric, hz]
  rfl

omit [IsScalarTower ℝ ℂ D] in
theorem projection_diff :
    MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,B) (P.f ∘ F.u) :=
  (P.smooth.mdifferentiable (by decide)).comp (F.smooth.mdifferentiable (by decide))

variable [MeasurableSpace T] [MeasurableSpace D] [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure T} {ν : Measure D} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    {a k : ℕ} {g : Balanced A₀ a} (b : S → Module.Basis (Fin a) ℂ B)
    (C : GraphVolume.Adapted A g (P.f ∘ F.u) k
      (fun i => plot (pullTwo D F.u Ω) (A.patch i).chart.symm)
      (fun s => b s) (fun s j => Complex.I • b s j))

include d in
theorem plot_orthogonal (i : Fin A.count) (x : T) (hx : x ∈ (A.patch i).chart.source)
    (r : B) (j : Fin k) :
    plot (pullTwo D F.u Ω) (A.patch i).chart.symm ((A.patch i).chart x)
      ![Global.D D D (A.patch i).chart x ((N) x r), (C.e i j).val] = 0 := by
  let v := Global.D D D (A.patch i).chart.symm ((A.patch i).chart x) (C.e i j).val
  have hv : F.π x v = 0 := (F.projection x v).trans (C.vertical F.projection_diff i x hx j)
  rw [plot_eval, (A.patch i).chart.left_inv hx]
  refine (congrArg (fun u => Global.val (pullTwo D F.u Ω) x ![u,v])
    (GraphVolume.reverse_chart A i x hx ((N) x r))).trans ?_
  exact F.orthogonal d x r v hv

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ B]

/-- The horizontal divergence-free columns follow from the determinant
ratio of the volume densities and the closed extension. -/
def balance (d : FactorData I θ H m e (fun y => Hamiltonian.bilinear (Global.val Ω y)) ζ L)
    (C : GraphVolume.Adapted A g (P.f ∘ F.u) k
      (fun i => plot (pullTwo D F.u Ω) (A.patch i).chart.symm)
      (fun s => b s) (fun s j => Complex.I • b s j))
    (hs : SmoothTwo Ω) (hc : ClosedTwo Ω) :
    HorizontalBalance (n := a) A B A₀.dim
      (fun x j => (N) x (b (P.f (F.u x)) j))
      (fun x j => (N) x (Complex.I • b (P.f (F.u x)) j)) := by
  have regular (i : Fin A.count) := smooth_closed_plot
    (SmoothTwo.pull F.smooth hs) (ClosedTwo.pull F.smooth hc)
    (A.patch i).chart.open_target (C.smooth i)
  exact (C.ofClosed (N)
    (fun i y hy => ((regular i).1.contDiffAt ((A.patch i).chart.open_target.mem_nhds hy)).of_le
      (by simp)) (fun i => (regular i).2) F.projection_diff
    (fun x r => (F.projection x _).symm.trans (((J) x).horizontal_proj r))
    (F.plot_orthogonal d b C)).toBalance

variable [OpensMeasurableSpace T] [BorelSpace D] [Measure.IsAddHaarMeasure ν]
    [FiniteDimensional ℂ D]

set_option maxHeartbeats 500000 in
theorem flat_to_higgs_of_volume (hs : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (p : F.Potentials d (fun x => b (P.f (F.u x))) (F.balance b d C hs hc))
    (flat : F.IsFlat H) : F.IsHiggs θ :=
  p.flat_to_higgs flat

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
