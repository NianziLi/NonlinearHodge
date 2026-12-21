import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothProductCoordinates
import Batteries.Tactic.OpenPrivate

/-! Differential of the inverse of an arbitrary smooth product trivialization.
The derivative has domain the actual tangent space of S × Y. -/

noncomputable section

open Filter Set TopologicalSpace ChartedSpace IsManifold
open scoped Manifold Topology ContDiff

namespace ComplexFiberBundle.Geometry.ComplexBundles.Trivialization

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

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

variable (P : ComplexFiberBundleOver B V X S Y) {W : Set S}
  {e : OpenPartialHomeomorph X (S × Y)}
  (he : SmoothTrivialization (B := B) (V := V) P.f W e)

open private modelDerivative derivUnique from NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothProductCoordinates

def patch (he : SmoothTrivialization (B := B) (V := V) P.f W e) (s : S) (t : Y) : ProductPatch P := by
  let c := e.trans ((chartAt B s).prod (chartAt V t))
  have hf : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c c.source :=
    he.forward_smooth s t
  have hg : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ c.symm c.target := by
    refine (he.inverse_smooth s t).mono ?_
    intro w hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hl (y : X) (hy : y ∈ c.source) : P.f y ∈ (chartAt B s).source := by
    rw [← he.over_base y hy.1]
    exact hy.2.1
  have ho (y : X) (hy : y ∈ c.source) : (c y).1 = chartAt B s (P.f y) := by
    change chartAt B s (e y).1 = chartAt B s (P.f y)
    rw [he.over_base y hy.1]
  exact ⟨s, c, hf, hg, hl, ho⟩

theorem inPatch {x : X} (hx : x ∈ e.source) {s : S}
    (hs : P.f x ∈ (chartAt B s).source) :
    x ∈ (patch P he s (e x).2).c.source := by
  refine ⟨hx, ?_, mem_chart_source V _⟩
  change (e x).1 ∈ (chartAt B s).source
  rwa [he.over_base x hx]

include he in
theorem inverseDifferentiable {x : X} (hx : x ∈ e.source) :
    MDifferentiableAt (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,B × V) e.symm (e x) := by
  let p := patch P he (e x).1 (e x).2
  have hx' : x ∈ p.c.source :=
    ⟨hx, mem_chart_source B (e x).1, mem_chart_source V (e x).2⟩
  have h := (p.backward.contMDiffAt (p.c.open_target.mem_nhds (p.c.map_source hx'))).mdifferentiableAt (by simp)
  have a := modelDerivative h
  rw [mdifferentiableAt_iff]
  refine ⟨e.symm.continuousAt (e.map_source hx), ?_⟩
  change DifferentiableWithinAt ℝ (fun u : B × V =>
    chartAt (B × V) (e.symm (e x)) (p.c.symm u)) _ (p.c x)
  rw [p.c.left_inv hx'] at a
  rw [e.left_inv hx]
  exact a.differentiableAt.differentiableWithinAt

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] [T2Space S]
  [SecondCountableTopology S] [IsManifold 𝓘(ℂ, B) 1 S] [T2Space Y]
  [SecondCountableTopology Y] [IsManifold 𝓘(ℝ, V) ∞ Y] in
private theorem slice {a : B → S} {b : B}
    (ha : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) a b) (t : Y) :
    MDifferentiableAt 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,V)) (fun u => (a u, t)) b ∧
    ∀ v : B, (mfderiv 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,V))
      (fun u => (a u, t)) b v : B × V) = (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) a b v, 0) := by
  have hp := ((modelDerivative ha).restrictScalars ℝ).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (chartAt V t t) b)
  have h : MDifferentiableAt 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,V)) (fun u => (a u, t)) b := by
    rw [mdifferentiableAt_iff]
    exact ⟨ha.continuousAt.prodMk continuousAt_const,
      hp.differentiableAt.differentiableWithinAt⟩
  refine ⟨h, fun v => ?_⟩
  rw [mfderiv, ite_eq_left h]
  have hr : Set.range (𝓘(ℝ,B) : B → B) = Set.univ := Set.range_id
  rw [hr, fderivWithin_univ]
  exact congrArg (fun L : B →L[ℝ] (B × V) => L v) hp.fderiv

/-- The actual inverse differential evaluated with zero fiber component. -/
def H (B V : Type u)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type v} [TopologicalSpace X] [ChartedSpace (B × V) X]
    {S : Type w} [TopologicalSpace S] [ChartedSpace B S]
    {Y : Type z} [TopologicalSpace Y] [ChartedSpace V Y]
    (e : OpenPartialHomeomorph X (S × Y)) (x : X) : B →ₗ[ℝ] RealT B V x :=
  ((mfderiv (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,B × V) e.symm (e x) :
    (B × V) →L[ℝ] (B × V)).toLinearMap).comp (LinearMap.inl ℝ B V)

/-- Compare the intrinsic derivative with the horizontal columns in
any product chart built using this same trivialization. -/
theorem inFrame (s : S) (t : Y) {x : X} (hx : x ∈ (patch P he s t).c.source)
    (v : B) :
    H B V e x ((patch P he s t).baseD x v) = (patch P he s t).horizontal x v := by
  let p := patch P he s t
  let c := chartAt B s
  let d := chartAt V t
  let b := c (P.f x)
  let y := (e x).2
  let k := fun z : B => (z, d y)
  let a := fun z : B => (c.symm z, y)
  have hb : P.f x ∈ c.source := p.lies x hx
  have hy : y ∈ d.source := hx.2.2
  have ha : a b = e x := by
    change (c.symm (c (P.f x)), (e x).2) = e x
    rw [c.left_inv hb, ← he.over_base x hx.1]
  have hk : k b = p.c x := by
    exact Prod.ext (p.over x hx).symm rfl
  have hs : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 c.symm b :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _) (c.map_source hb)
  obtain ⟨da, dva⟩ := slice (V := V) (hs.mdifferentiableAt (by simp)) y
  have de : MDifferentiableAt (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,B × V) e.symm (a b) := by
    rw [ha]
    exact inverseDifferentiable P he hx.1
  have dk := (hasFDerivAt_id (𝕜 := ℝ) b).prodMk (hasFDerivAt_const (𝕜 := ℝ) (d y) b)
  have mk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B × V) k b :=
    mdifferentiableAt_iff_differentiableAt.mpr dk.differentiableAt
  have dvk : (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) k b v : B × V) = (v, 0) :=
    congrArg (fun L : B →L[ℝ] B × V => L v) (derivUnique (𝕜 := ℝ) (E := B) (F := B × V) (modelDerivative mk) dk)
  have di : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) p.c.symm (k b) := by
    rw [hk]
    exact (p.backward.contMDiffAt
      (p.c.open_target.mem_nhds (p.c.map_source hx))).mdifferentiableAt (by simp)
  have same : e.symm ∘ a = p.c.symm ∘ k := by
    funext z
    change e.symm (c.symm z, y) = e.symm (c.symm z, d.symm (d y))
    rw [d.left_inv hy]
  have eq := congrArg (fun f : B → X =>
    (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) f b : B →L[ℝ] B × V) v) same
  rw [mfderiv_comp b de da, mfderiv_comp b di mk] at eq
  change (mfderiv (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,B × V) e.symm (a b) :
    B × V →L[ℝ] B × V) (mfderiv 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,V))
      (fun z => (c.symm z, y)) b v) =
    (mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) p.c.symm (k b) :
      B × V →L[ℝ] B × V) (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) k b v) at eq
  rw [ha, hk, dva v] at eq
  exact eq.trans (congrArg (fun w : B × V =>
    (mfderiv 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) p.c.symm (p.c x) :
      B × V →L[ℝ] B × V) w) dvk)

include he in
theorem rightInverse {x : X} (hx : x ∈ e.source) (v : B) :
    bundleD (B := B) (V := V) P.f x (H B V e x v) = v := by
  let p := patch P he (P.f x) (e x).2
  have h : x ∈ p.c.source := inPatch P he hx (mem_chart_source B (P.f x))
  obtain ⟨b, rfl⟩ := (p.baseInfo h).1.2 v
  rw [inFrame P he _ _ h]
  exact p.projection h (b, 0)

end ComplexFiberBundle.Geometry.ComplexBundles.Trivialization

end
