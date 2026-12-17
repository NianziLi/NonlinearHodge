import ComplexFiberBundle.Geometry.HodgeVariation.GeometricHiggsHamiltonian

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ}

def coefficientMap (j : CurveAtlas S κ) (i : κ) (z : ℂ) :
    (quadratic j) →ₗ[ℂ] ℂ where
  toFun q := q.val i z
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    [T2Space S] [CompactSpace S] [ConnectedSpace S]

/-- The differential of the degree-two invariant on a genuine quotient
chart, tested by every linear functional on holomorphic quadratics.
The finite sample is used in the proof only. -/
theorem quadratic_derivative_exists (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts) :
    ∃ d : Coord C.D.dim →ₗ[ℂ] (quadratic j),
      ∀ L : (quadratic j) →ₗ[ℂ] ℂ,
        HasFDerivAt (chartPull C (fun w => L (fiberQuadratic (j := j) pr hc w)))
          (L.comp d).toContinuousLinearMap t.val := by
  obtain ⟨p⟩ := (inferInstance : Nonempty S)
  obtain ⟨i,hi⟩ := j.cover p
  let x := j.e i p
  obtain ⟨r,hr,hD⟩ := Metric.isOpen_iff.mp (j.e i).open_target x ((j.e i).map_source hi)
  obtain ⟨s,R,hR⟩ := QuadraticControl.reconstruct_in_disc j i x r hr hD
  let V (l : s) : Fiber F A j.e H e → ℂ := fiberSquare pr hc (hD l.val.property)
  let f (y : Coord C.D.dim) (l : s) : ℂ := chartPull C (V l) y
  have hf : DifferentiableAt ℂ f t.val :=
    differentiableAt_pi.mpr fun l => chartPull_diff C (V l) t
      (square_on_chart pr hc (hD l.val.property) C t)
  refine ⟨R.comp (fderiv ℂ f t.val).toLinearMap,?_⟩
  intro L
  let B := (L.comp R).toContinuousLinearMap
  have hd := B.hasFDerivAt.comp t.val hf.hasFDerivAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [C.openD.mem_nhds t.property] with y hy
  let v : C.D.Pts := ⟨y,hy⟩
  have he : f v.val = fun l : s =>
      (fiberQuadratic (j := j) pr hc (C.c v)).val i l.val.val := by
    funext l
    exact (chartPull_val C (V l) v).trans
      (squareTable_eq (j := j) pr hc (C.c v) (hD l.val.property)).symm
  change chartPull C _ v.val = L (R (f v.val))
  rw [chartPull_val,he,hR]

def dQuadratic (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts) :
    Coord C.D.dim →ₗ[ℂ] (quadratic j) :=
  (quadratic_derivative_exists (j := j) pr hc C t).choose

theorem dQuadratic_spec (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts)
    (L : (quadratic j) →ₗ[ℂ] ℂ) :
    HasFDerivAt (chartPull C (fun w => L (fiberQuadratic (j := j) pr hc w)))
      (L.comp (dQuadratic (j := j) pr hc C t)).toContinuousLinearMap t.val :=
  (quadratic_derivative_exists (j := j) pr hc C t).choose_spec L

theorem dQuadratic_unique (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts)
    (d : Coord C.D.dim →ₗ[ℂ] (quadratic j))
    (hd : ∀ L : (quadratic j) →ₗ[ℂ] ℂ,
        HasFDerivAt (chartPull C (fun w => L (fiberQuadratic (j := j) pr hc w)))
          (L.comp d).toContinuousLinearMap t.val) :
    d = dQuadratic (j := j) pr hc C t := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext i z
  exact DFunLike.congr_fun ((hd (coefficientMap j i z)).unique
    (dQuadratic_spec (j := j) pr hc C t (coefficientMap j i z))) v

theorem dQuadratic_transition (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C B : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts) (s : B.D.Pts)
    (he : C.c t = B.c s) (v : Coord C.D.dim) :
    dQuadratic (j := j) pr hc C t v =
      dQuadratic (j := j) pr hc B s (fderiv ℂ (C.transition B) t.val v) := by
  apply Subtype.ext
  funext i z
  let L := coefficientMap j i z
  let f (w : Fiber F A j.e H e) := L (fiberQuadratic (j := j) pr hc w)
  have h₁ := dQuadratic_spec (j := j) pr hc C t L
  have h₂ := dQuadratic_spec (j := j) pr hc B s L
  have htr := chartPull_transition (fixed_stable F A j.e H e) C B f t s he h₂.differentiableAt
  dsimp only [f] at htr
  rw [h₁.fderiv,h₂.fderiv] at htr
  exact DFunLike.congr_fun htr v

theorem dHamiltonian_apply (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) (t : C.D.Pts)
    (ξ : RealTangent j) (v : Coord C.D.dim) :
    fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) t.val v =
      (1/4 : ℂ) * functional ξ (dQuadratic (j := j) pr hc C t v) :=
  DFunLike.congr_fun (dQuadratic_spec (j := j) pr hc C t (quarterIntegral ξ)).fderiv v

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
