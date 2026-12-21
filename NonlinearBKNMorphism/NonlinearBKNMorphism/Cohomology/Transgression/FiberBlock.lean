import NonlinearBKNMorphism.Cohomology.Transgression.FiberOverlap

/-!
# Differential of a change of submersion charts

The top block is the derivative of the base coordinate change, the
vertical block is the derivative appearing in the fiberwise change
of variables formula, and the remaining block may be arbitrary.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ μ' : Measure X} {τ τ' : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    {r : OpenPartialHomeomorph S B} (Q : SubmersionAtlas μ' τ' ν f r)
    (i : Fin P.count) (j : Fin Q.count)

def changeMap : B × V → B × V := (Q.patch j).chart ∘ (P.patch i).chart.symm

theorem changeMap_smooth :
    ContDiffOn ℝ ∞ (P.changeMap Q i j)
      ((P.patch i).chart.symm.trans (Q.patch j).chart).source :=
  contMDiffOn_iff_contDiffOn.mp ((Q.forward j).comp
    ((P.inverse i).mono inter_subset_left) fun _ hz => hz.2)

variable {P Q i j} {s : S} {z : V}

theorem changeMap_smoothAt (hz : z ∈ P.overlap Q i j (q s)) :
    ContDiffAt ℝ ∞ (P.changeMap Q i j) (q s,z) :=
  (P.changeMap_smooth Q i j).contDiffAt
    (((P.patch i).chart.symm.trans (Q.patch j).chart).open_source.mem_nhds hz)

theorem changeMap_base (hs : s ∈ q.source) (hz : z ∈ P.overlap Q i j (q s))
    (ha : DifferentiableAt ℝ (r ∘ q.symm) (q s)) (u : B × V) :
    (fderiv ℝ (P.changeMap Q i j) (q s,z) u).1 =
      fderiv ℝ (r ∘ q.symm) (q s) u.1 := by
  let c := (P.patch i).chart
  let d := (Q.patch j).chart
  have he : Prod.fst ∘ P.changeMap Q i j =ᶠ[𝓝 (q s,z)] (r ∘ q.symm) ∘ Prod.fst := by
    filter_upwards [(c.symm.trans d).open_source.mem_nhds hz,
      continuous_fst.continuousAt.preimage_mem_nhds
        (q.open_target.mem_nhds (q.map_source hs))] with t ht hy
    exact (Q.projects j _ ht.2).trans (congrArg r (P.inverse_projects i ht.1 hy))
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ differentiableAt_fst ((changeMap_smoothAt hz).differentiableAt (by simp)),
    fderiv_comp (q s,z) (g := r ∘ q.symm) (f := Prod.fst) ha differentiableAt_fst, fderiv_fst, fderiv_fst] at hd
  exact DFunLike.congr_fun hd u

theorem changeMap_vertical (hs : s ∈ q.source) (hz : z ∈ P.overlap Q i j (q s))
    (ha : DifferentiableAt ℝ (r ∘ q.symm) (q s)) (v : V) :
    fderiv ℝ (P.changeMap Q i j) (q s,z) (0,v) =
      (0,fderiv ℝ (P.verticalChange Q i j (q s)) z v) := by
  have h : HasFDerivAt (fun w : V => (q s,w)) (ContinuousLinearMap.inr ℝ B V) z :=
    (hasFDerivAt_const (q s) z (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
  have h' := (changeMap_smoothAt hz).differentiableAt (by simp)
  have he := (h'.hasFDerivAt.comp z h).snd.fderiv
  refine Prod.ext ((changeMap_base hs hz ha _).trans (map_zero _)) ?_
  exact DFunLike.congr_fun he.symm v

/-- Pull back from the second set of coordinates and then change to the first. -/
theorem inverse_changeMap_D (hs : s ∈ q.source) (hz : z ∈ P.overlap Q i j (q s)) :
    D (B × V) (B × V) (P.patch i).chart.symm (q s,z) =
      (D (B × V) (B × V) (Q.patch j).chart.symm
        (r s,P.verticalChange Q i j (q s) z)).comp (fderiv ℝ (P.changeMap Q i j) (q s,z)) := by
  let c := (P.patch i).chart
  let d := (Q.patch j).chart
  have he : d.symm ∘ P.changeMap Q i j =ᶠ[𝓝 (q s,z)] c.symm := by
    filter_upwards [(c.symm.trans d).open_source.mem_nhds hz] with t ht
    exact d.left_inv ht.2
  have hh := he.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B × V))
  have hd : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) d.symm (P.changeMap Q i j (q s,z)) :=
    ((Q.inverse j).contMDiffAt (d.open_target.mem_nhds (d.map_source hz.2))).mdifferentiableAt
      (by simp)
  rw [mfderiv_comp _ hd ((changeMap_smoothAt hz).differentiableAt (by simp)).mdifferentiableAt,
    mfderiv_eq_fderiv, show P.changeMap Q i j (q s,z) = _ from chart_verticalChange hs hz] at hh
  exact hh.symm

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

