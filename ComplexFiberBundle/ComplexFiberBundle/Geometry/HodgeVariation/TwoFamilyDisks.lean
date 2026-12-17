import ComplexFiberBundle.Geometry.HodgeVariation.RelativeCover

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ σ : Type} {Λ : Type*} {D : CurveDisks X ι}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {Y : Type*} [TopologicalSpace Y]

open DiskMotion
set_option maxHeartbeats 2400000

variable {M : Cover D A κ} [CompleteSpace A]

/-- The analytic transitions of the moving charts are used on their
overlaps, even though the individual perturbations are only smooth. -/
def DiskMotion.Cover.Embeddings.relativeCover (E : M.Embeddings) :
    RelativeCover M.U A (A × X) where
  p := Prod.fst
  m := fun x => (0,x)
  e := fun i => D.e (M.index i)
  E := E.chart
  mem i _ hx := by rw [E.source_eq]; exact ⟨E.zero,hx⟩
  center i x _ := by rw [E.formula,map_zero,zero_mul,add_zero]
  fst i y _ := by rw [← Prod.eta y,E.formula]
  hol i j x hi hj := by
    have h := E.analytic_transition i j E.zero hi hj
    rwa [E.formula,map_zero,zero_mul,add_zero] at h
  adapted i x hx :=
    ⟨(M.incl i hx).1,(D.d _).inverse x (M.incl i hx).1,(D.d _).forward x (M.incl i hx).1⟩

namespace DiskRefinement
variable {V : Λ → Set X} (F : DiskRefinement D M.index M.U V σ)

/-- Affine normalization of the moving charts gives the target model
with exactly the same central disk coordinates as the source. -/
def targetFamily (E : M.Embeddings) : DiskFamily F.disks A (A × X) :=
  E.relativeCover.normalize F.disks F.index (fun i => (F.φ i).toOpenPartialHomeomorph)
    (fun i _ hx => (F.inner_mem i hx).1) (by
      intro i x _
      refine ⟨mem_univ _,(F.chart_apply i x).symm,?_,?_⟩
      · change AnalyticAt ℂ (F.φ i) _
        exact (analyticAt_id.sub analyticAt_const).mul analyticAt_const
      · change AnalyticAt ℂ (F.φ i).symm _
        rw [show ⇑(F.φ i).symm = (fun z => z * F.scale i + F.center i) from
          funext (F.φ_symm_apply i)]
        exact (analyticAt_id.mul analyticAt_const).add analyticAt_const)

theorem targetFormula (E : M.Embeddings) (i j : σ) :
    (F.targetFamily E).trans j i =
      F.rebase (fun k l => Prod.snd ∘ E.changeMap l k) i j := rfl

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  {N : Cover D B κ}

theorem model [Fintype σ] [T2Space X] (F : DiskRefinement D N.index N.U V σ)
    (E : N.Embeddings) :
    F.disks.tangentAtlas.Model (F.rebase (fun i j => Prod.snd ∘ E.changeMap j i)) :=
  (F.targetFamily E).model

omit [CompleteSpace A] in
theorem simultaneous [CompactSpace X] [T2Space X] (E : N.Embeddings) (L : RelativeCover V A Y)
    (ho : ∀ j, IsOpen (V j)) (hv : ∀ x, ∃ j, x ∈ V j) :
    ∃ n, ∃ F : DiskRefinement D N.index N.U V (Fin n),
      F.disks.tangentAtlas.Trial (F.sourceFamily L).trans ∧
      F.disks.tangentAtlas.Model (F.rebase (fun i j => Prod.snd ∘ E.changeMap j i)) := by
  obtain ⟨n,⟨F⟩⟩ := exists_refinement D N.index N.U V N.op
    (fun i _ hx => (N.incl i hx).1) N.all ho hv
  exact ⟨n,F,F.trial L,F.model E⟩

end DiskRefinement
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
