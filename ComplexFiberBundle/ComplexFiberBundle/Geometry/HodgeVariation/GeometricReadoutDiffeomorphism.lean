import ComplexFiberBundle.Geometry.HodgeVariation.GeometricLayerDiffeomorphism
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeComparisonReadout

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}

/-- The original coarse chart embeddings into the relative quotient. -/
def sourceFamily (plots : Plots D) (hr : ParamStable plots)
    (hc : ∀ x, ∃ C : GeometricChart plots, x ∈ range C.c) :
    letI := familyTopology plots
    ChartFamily (id : D → D) plots := by
  letI := familyTopology plots
  exact {
    stable := hr
    lift := fun C => C.c
    agrees := fun _ _ => rfl
    embed := chart_embedding
    cover := hc
  }

/-- The smooth locus of the actual differential connection quotient. -/
def targetFamily (L : ComplexLieChart e) (C : CurveCoordinates A) :
    ChartFamily (Subtype.val : SmoothPart L C → Space L C) (Classifying L C) where
  stable := classifying_stable L C
  lift := chartPoint
  agrees := fun _ _ => rfl
  embed := chartPoint_open
  cover := by
    intro x
    obtain ⟨B,z,hz⟩ := x.property
    exact ⟨B,z,Subtype.ext hz⟩

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {E Z ι η Δ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → S → Type*} [∀ a s, TopologicalSpace (V a s)]
    (J : ∀ a s, Atlas (V a s) E (CurveFiber f s) G ι)
    (K : Charts G Z η) (k : η)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)

/-- The given marked readout yields a real analytic diffeomorphism of
the original quotients on every chart dimension, over the same base.
No additional covering or constant dimension assumption is needed. -/
theorem readout_diffeomorphism [T2Space G] [ConnectedSpace G] (hsemi : SemisimpleGroup G)
    (h : ∀ s, Marked.AtBase J (curves A genus) K k s ≃ FiberSpace L (curveCoordinates A) s)
    (hr : WithinFiber (total J K k genus h) (relPlots J K k genus A))
    (hχ : ∀ z, ReadoutAt (total J K k genus h) (relPlots J K k genus A)
      (basePoint (A := A) J K k genus) z) :
    letI := familyTopology (relPlots J K k genus A)
    let R := targetFamily L (curveCoordinates A)
    ∃ M : ChartFamily (id : Marked.Total J (curves A genus) K k → _) (relPlots J K k genus A),
      (∀ x, ∃! n, x ∈ M.layer n) ∧ (∀ y, ∃! n, y ∈ R.layer n) ∧
      ∀ n, IsClosed (M.layer n) ∧ IsClosed (R.layer n) ∧
        letI := (M.realization n).charts
        letI := (R.realization n).charts
        ∃ F : Diffeomorph 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ↥(M.layer n) ↥(R.layer n) ω,
          ∀ x, (F x).val = total J K k genus h x.val ∧
            (F x).val.val.1 = basePoint (A := A) J K k genus x.val := by
  let := familyTopology (relPlots J K k genus A)
  intro R
  have hc : ∀ x, ∃ C : GeometricChart (relPlots J K k genus A), x ∈ range C.c := by
    intro x
    obtain ⟨C,_,p,_,_,hp,_⟩ := hχ x
    exact ⟨C,p,hp⟩
  let M := sourceFamily _ (rel_stable J K k genus A) hc
  obtain ⟨g,he,hf,hb⟩ := comparison_of_readout J K k genus hsemi h hr hχ
  have hf' : M.Analytic R g.toEquiv := hf
  have hb' : R.Analytic M g.toEquiv.symm := by
    intro B C y x hxy
    exact hb C B x y (g.toEquiv.symm_apply_eq.mp hxy).symm
  refine ⟨M,?_,?_,?_⟩
  · intro x
    obtain ⟨n,hn⟩ := M.layer_cover x
    exact ⟨n,hn,fun _ hm => hf'.layer_unique hb' hm hn⟩
  · intro y
    obtain ⟨n,hn⟩ := R.layer_cover y
    exact ⟨n,hn,fun _ hm => hb'.layer_unique (f := g.toEquiv.symm) hf' hm hn⟩
  · intro n
    refine ⟨hf'.layer_closed hb' n,hb'.layer_closed (f := g.toEquiv.symm) hf' n,
      ChartFamily.layerDiffeomorph g hf' hb' n,fun x => ?_⟩
    have hx : g x.val = total J K k genus h x.val := congrArg (fun F => F x.val) he
    exact ⟨hx,(congrArg (fun p => p.val.1) hx).trans (total_over J K k genus h x.val)⟩

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
