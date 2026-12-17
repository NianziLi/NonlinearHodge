import ComplexFiberBundle.Geometry.ComplexBundles.FiberManifold

/-! # Vanishing of Kodaira–Spencer in local product coordinates -/

noncomputable section
open CategoryTheory TopologicalSpace Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
open CoverDolbeault

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

variable (s : S) (anchor : Atlas.Fiber f s)
local notation "F" => TopCat.of (Atlas.Fiber f s)

/-- In charts from one product trivialization around the fiber, a change
of vertical coordinates is a holomorphic change of fiber chart alone. -/
def ProductChartsAlong : Prop :=
  ∀ (x : Atlas.Fiber f s) (i j : ι), x.val ∈ U.U i → x.val ∈ U.U j →
    ∃ g : V → V, DifferentiableAt ℂ g (k.chart i x.val).2 ∧
      (fun y => (k.chart j y).2) =ᶠ[𝓝 x.val] (fun y => g (k.chart i y).2)

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
/-- In product charts the standard horizontal lifts agree: differentiation
of the transition sends a coordinate horizontal vector to a vector with
zero vertical component. -/
theorem standardSplitting_eq_of_productCharts (h : ProductChartsAlong (k := k) s)
    (x : Atlas.Fiber f s) (i j : ι) (hi : x.val ∈ U.U i) (hj : x.val ∈ U.U j) (v : B) :
    (k.standardSplitting i ⟨x.val,hi⟩).val v =
      (k.standardSplitting j ⟨x.val,hj⟩).val v := by
  obtain ⟨g, hg, germ⟩ := h x i j hi hj
  let xi : U.U i := ⟨x.val,hi⟩
  let xj : U.U j := ⟨x.val,hj⟩
  let H := (k.standardSplitting i xi).val v
  have dI := (hasMFDerivAt_snd (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,V)) (k.chart i x.val)).comp
    (I := 𝓘(ℂ,E)) (f := k.chart i) x.val (k.total_derivative i xi)
  have dJ := (hasMFDerivAt_snd (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,V)) (k.chart j x.val)).comp
    (I := 𝓘(ℂ,E)) (f := k.chart j) x.val (k.total_derivative j xj)
  have de := dJ.mfderiv.symm.trans ((germ.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,V))).trans
    ((hg.hasFDerivAt.hasMFDerivAt.comp x.val dI).mfderiv))
  have vert := DFunLike.congr_fun de H
  change (k.totalD j xj H).2 = fderiv ℂ g _ ((k.totalD i xi H).2) at vert
  apply (k.totalD j xj).injective
  rw [k.standard_coordinates]
  refine Prod.ext ?_ ?_
  · erw [k.base_block, (k.standardSplitting i xi).property]
  · change (k.totalD j xj H).2 = 0
    have eqI : k.totalD i xi H = (k.baseD i xi v, 0) := k.standard_coordinates i xi v
    simpa [eqI] using vert

/-- The restriction of the local product horizontal lift to the full
fiber is a global holomorphic section lifting a constant tangent vector. -/
def productFiberLift (h : ProductChartsAlong (k := k) s) (v : TangentSpace 𝓘(ℂ,B) s) :
    (fiberTangentSequence (k := k) s anchor).total.sections ⊤ := by
  let m (t : Atlas.Fiber f s) := (k.standardSplitting (k.fiberIndex s t) (k.fiberPoint s t)).val v
  refine ⟨fun t => m t.val, ?_⟩
  intro x i hx
  let b := mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) (k.base i.val) s v
  let D : Opens F := ⟨(k.fiberChart s i.val anchor i.property).source,
    (k.fiberChart s i.val anchor i.property).open_source⟩
  refine ⟨fun _ => (b, (0 : V)), differentiableAt_const _, D, hx, le_top, fun _ hz => hz, ?_⟩
  intro z
  let y : U.U i.val := ⟨z.val.val, z.property⟩
  have eqM := standardSplitting_eq_of_productCharts s h z.val (k.fiberIndex s z.val) i.val
    (k.fiberPoint s z.val).property y.property v
  change (b, 0) = k.totalD i.val y (m z.val)
  have e : m z.val = (k.standardSplitting i.val y).val v := eqM
  erw [e, k.standard_coordinates]
  exact Prod.ext (congrArg (fun d : B →L[ℂ] B => d v)
    (baseD_on_fiber (k := k) s i.val y z.val.property)).symm rfl

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} F) :=
  SheafComparison.standardHasExt F

/-- In an atlas of product charts along the given fiber, the intrinsic
Kodaira–Spencer map is zero in all base directions. -/
theorem intrinsicKodairaSpencerAt_eq_zero_of_productCharts
    (h : ProductChartsAlong (k := k) s) (v : TangentSpace 𝓘(ℂ,B) s) :
    C.intrinsicKodairaSpencerAt s anchor v = 0 := by
  have zero : C.kodairaSpencerAt s anchor v = 0 :=
    (fiberTangentSequence (k := k) s anchor).connecting_eq_zero_of_lift
      (C.fiberTangentSequence_shortExact s anchor) (constantBaseVector (k := k) s anchor v)
      (productFiberLift s anchor h v) (fun x =>
        (k.standardSplitting (k.fiberIndex s x.val) (k.fiberPoint s x.val)).property v)
  unfold intrinsicKodairaSpencerAt
  rw [zero, map_zero]

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
