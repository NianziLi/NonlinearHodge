import ComplexFiberBundle.Geometry.HodgeVariation.GroupAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
open OrbitDefect
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : Type*} [Group G] [TopologicalSpace G] (L : LieCharts G)
local notation "V" => Coord L.dim

/-- The orbit-defect atlas uses exactly the prescribed complex Lie charts. -/
abbrev dolbeaultCharts : Charts G V G where
  c := L.coord
  cover x := ⟨x,L.mem x⟩
  change := by
    intro i j x hx hj
    let e := (L.coord i).symm.trans (L.coord j)
    have h : DifferentiableOn ℂ e e.source := L.compatible i j
    exact ((differentiableOn_analyticOnNhd e.open_source h x ⟨hx,hj⟩).contDiffAt
      (n := ∞)).restrict_scalars ℝ

theorem dolbeaultChange (i j : G) (x : V) (hx : x ∈ (L.coord i).target)
    (hj : (L.coord i).symm x ∈ (L.coord j).source) :
    DifferentiableAt ℂ ((L.coord j) ∘ (L.coord i).symm) x := by
  let e := (L.coord i).symm.trans (L.coord j)
  have h : DifferentiableOn ℂ e e.source := L.compatible i j
  exact h.differentiableAt (e.open_source.mem_nhds ⟨hx,hj⟩)

theorem dolbeaultMul (i j k : G) (x y : V) (hx : x ∈ (L.coord i).target)
    (hy : y ∈ (L.coord j).target) (hk : (L.coord i).symm x * (L.coord j).symm y ∈
      (L.coord k).source) :
    DifferentiableAt ℂ (fun p : V × V =>
      L.coord k ((L.coord i).symm p.1 * (L.coord j).symm p.2)) (x,y) := by
  let := L.charts
  have := L.analytic
  have dx := (mdifferentiable_chart (I := 𝓘(ℂ,V)) i).symm.mdifferentiableAt hx
  have dy := (mdifferentiable_chart (I := 𝓘(ℂ,V)) j).symm.mdifferentiableAt hy
  have dk := (mdifferentiable_chart (I := 𝓘(ℂ,V)) k).mdifferentiableAt hk
  have df : MDifferentiableAt 𝓘(ℂ,V × V) 𝓘(ℂ,V) Prod.fst (x,y) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have ds : MDifferentiableAt 𝓘(ℂ,V × V) 𝓘(ℂ,V) Prod.snd (x,y) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have hm : HolMul V G :=
    (contMDiff_mul (I := 𝓘(ℂ,V)) (n := ⊤)).mdifferentiable (by simp)
  exact mdifferentiableAt_iff_differentiableAt.mp
    (dk.comp (x,y) ((hm _).comp (x,y) ((dx.comp _ df).prodMk (dy.comp _ ds))))

theorem dolbeaultInv (i j : G) (x : V) (hx : x ∈ (L.coord i).target)
    (hj : ((L.coord i).symm x)⁻¹ ∈ (L.coord j).source) :
    DifferentiableAt ℂ (fun z => L.coord j ((L.coord i).symm z)⁻¹) x := by
  let := L.charts
  have := L.analytic
  have dx := (mdifferentiable_chart (I := 𝓘(ℂ,V)) i).symm.mdifferentiableAt hx
  have dj := (mdifferentiable_chart (I := 𝓘(ℂ,V)) j).mdifferentiableAt hj
  have hi : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (fun x : G => x⁻¹) :=
    (contMDiff_inv (I := 𝓘(ℂ,V)) (n := ⊤)).mdifferentiable (by simp)
  exact mdifferentiableAt_iff_differentiableAt.mp (dj.comp x ((hi _).comp x dx))

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
