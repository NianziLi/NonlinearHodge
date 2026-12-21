import NonlinearBKNMorphism.Geometry.Correspondence.MixedGraph

/-!
# The horizontal balance of a graph for two symplectic connections

The normal lift is orthogonal because each unshifted lift is orthogonal
in its own factor and the two restrictions are the fiber forms. The
horizontal blocks of the ambient forms are never prescribed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs
open Coupling Coupling.Global Sections Bochner MeasureTheory SmoothMorphism Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

namespace SmoothMorphism

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q} {metric : GraphMetric P Q I}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}

    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (res₁ : ∀ x (v w : verticalSpace B V P.f x), ω₁ x v.val w.val = ((metric.first x).form v w).im)
    (res₂ : ∀ z (v w : verticalSpace B W Q.f z), ω₂ z v.val w.val = ((metric.second z).form v w).im)
    (orth₁ : ∀ x r (v : verticalSpace B V P.f x), ω₁ x ((H.unshift I θ).lift x r) v.val = 0)
    (orth₂ : ∀ z r (v : verticalSpace B W Q.f z), ω₂ z ((G.unshift K η).lift z r) v.val = 0)

include res₁ res₂ orth₁ orth₂ in
theorem graphForm_orthogonal_of_restrictions (x : X) (r : B) (v : verticalSpace B V P.f x) :
    F.graphForm ω₁ ω₂ x ((F.unitaryChart metric hf).normalLift K θ η H G x r) v.val = 0 := by
  let C := F.unitaryChart metric hf
  let u := C.identify x (v, F.dv x v)
  have hv : C.verticalInclusion x u = (v.val, F.d x v.val) := by
    simp [u, GraphChart.verticalInclusion]
  have ht : u ∈ C.tangent x := (C.image x _).mpr rfl
  have hp := C.normalPair_mem K θ η H G x r
  have hzero := (Submodule.mem_orthogonal' _ _).mp hp u ht
  have res (a b : F.HilbertPair x) :
      GraphChart.ambientForm ω₁ ω₂ F x (C.verticalInclusion x a)
        (C.verticalInclusion x b) = (inner ℂ a b).im := by
    let y := (C.identify x).symm a
    let z := (C.identify x).symm b
    change ω₁ x y.1.val z.1.val + ω₂ (F.map x) y.2.val z.2.val = _
    rw [res₁, res₂, ← Complex.add_im, ← (F.unitaryChart_isUnitaryFor metric hf).isometric]
    simp [y, z, C]
  change GraphChart.ambientForm ω₁ ω₂ F x
    (C.normalLift K θ η H G x r, F.d x (C.normalLift K θ η H G x r))
    (v.val, F.d x v.val) = 0
  rw [C.graph_normal_lift, ← hv, map_add, LinearMap.add_apply, res, hzero,
    Complex.zero_im, add_zero, hv]
  change ω₁ x _ v.val + ω₂ (F.map x) _ (F.dv x v).val = 0
  rw [orth₁, orth₂, add_zero]

end SmoothMorphism

namespace Hamiltonian

variable {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
    (hs : SmoothConjugateField P θbar) (ht : SmoothConjugateField Q ηbar)
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    [MeasurableSpace X] [MeasurableSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S]
    [FiniteDimensional ℝ B]
    {μ : Measure X} {ν : Measure (B × V)} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    {a k : ℕ} {g : Balanced A₀ a} (b : S → Module.Basis (Fin a) ℂ B)
    (J : GraphVolume.Adapted A g P.f k
      (fun i => Global.plot (F.graphExtension Ω₁ Ω₂) (A.patch i).chart.symm)
      (fun s => b s) (fun s j => Complex.I • b s j))
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (m₁ : MixedClosed (B × V) B P.f Ω₁) (m₂ : MixedClosed (B × V) B Q.f Ω₂)

local notation "mGraph" => bundleMetric H g₁ g₂ h
local notation "D₁" => shiftedHorizontal P H θ θbar hs
local notation "D₂" => shiftedHorizontal Q G η ηbar ht
local notation "N" => GraphChart.normalLift (F.unitaryChart mGraph hf) (inducedJ Q G)
  (realHiggs P θ) (realHiggs Q η) D₁ D₂
local notation "Ug" => (fun (x : X) (j : Fin a) => (N) x (b (P.f x) j))
local notation "Vg" => (fun (x : X) (j : Fin a) => (N) x (Complex.I • b (P.f x) j))

omit [FiniteDimensional ℝ B] in
include ind₁ ind₂ in
theorem graphPlot_orthogonal_mixed (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (r : B) (j : Fin k) :
    plot (F.graphExtension Ω₁ Ω₂) (A.patch i).chart.symm ((A.patch i).chart x)
      ![D (B × V) (B × V) (A.patch i).chart x ((N) x r), (J.e i j).val] = 0 := by
  have hv := J.vertical (P.smooth.mdifferentiable (by decide)) i x hx j
  let v : verticalSpace B V P.f x :=
    ⟨D (B × V) (B × V) (A.patch i).chart.symm ((A.patch i).chart x) (J.e i j).val, hv⟩
  rw [plot_eval, (A.patch i).chart.left_inv hx]
  refine (congrArg (fun a : B × V => Global.val (F.graphExtension Ω₁ Ω₂) x ![a,v.val])
    (GraphVolume.reverse_chart A i x hx ((N) x r))).trans ?_
  exact (F.graphExtension_eval (Ω₁ := Ω₁) (Ω₂ := Ω₂) x _ _).trans
    (F.graphForm_orthogonal_of_restrictions (metric := mGraph) hf
      (fun y u w => (ind₁.restricts y u w).trans (fiberHermitian_im P g₁ y u w).symm)
      (fun y u w => (ind₂.restricts y u w).trans (fiberHermitian_im Q g₂ y u w).symm)
      (fun y b u => by rw [shifted_unshift]; exact ind₁.orthogonal y b u)
      (fun y b u => by rw [shifted_unshift]; exact ind₂.orthogonal y b u) x r v)

include m₁ m₂ smooth₁ smooth₂ in
/-- The two vertical arguments in the mixed derivative are the images
of the constant basis vectors in the kernel of the coordinate projection. -/
theorem graphPlot_mixed (i : Fin A.count) (y : B × V) (hy : y ∈ (A.patch i).chart.target)
    (u : B × V) (j l : Fin k) :
    extDeriv (plot (F.graphExtension Ω₁ Ω₂) (A.patch i).chart.symm) y
      ![u,(J.e i j).val,(J.e i l).val] = 0 := by
  let c := (A.patch i).chart
  have hv (r : Fin k) : D (B × V) B (P.f ∘ c.symm) y (J.e i r).val = 0 := by
    have h := J.vertical (P.smooth.mdifferentiable (by decide)) i (c.symm y) (c.map_target hy) r
    change D (B × V) B P.f (c.symm y)
      (D (B × V) (B × V) c.symm (c (c.symm y)) (J.e i r).val) = 0 at h
    rw [c.right_inv hy] at h
    unfold D
    rw [mfderiv_comp y (P.smooth.mdifferentiable (by decide) _) (A.inverse_diff i y hy)]
    exact h
  exact graph_mixed F smooth₁ smooth₂ m₁ m₂ c.symm c.target c.open_target (J.smooth i)
    y hy u _ _ (hv j) (hv l)

include ind₁ ind₂ smooth₁ smooth₂ m₁ m₂ in
/-- Balance for the graph of a fiberwise holomorphic map. Mixed
closedness is enough, even if both horizontal blocks vary freely. -/
def graphBalance_mixed : HorizontalBalance A B A₀.dim Ug Vg := by
  have hs' : Subfibrations.SmoothTwo (F.graphExtension Ω₁ Ω₂) := graph_smooth F smooth₁ smooth₂
  have regular (i : Fin A.count) :=
    regularity_plot hs' (A.patch i).chart.open_target (J.smooth i)
  exact (J.ofMixed (N)
    (fun i y hy => ((regular i).1.contDiffAt ((A.patch i).chart.open_target.mem_nhds hy)).of_le
      (by simp)) (graphPlot_mixed F b J smooth₁ smooth₂ m₁ m₂)
    (P.smooth.mdifferentiable (by decide))
    ((F.unitaryChart mGraph hf).normalLift_base (inducedJ Q G)
      (realHiggs P θ) (realHiggs Q η) D₁ D₂)
    (graphPlot_orthogonal_mixed F hf h θ η θbar ηbar hs ht ind₁ ind₂ b J)).toBalance

end Hamiltonian
end NonlinearBKNMorphism.Graphs
