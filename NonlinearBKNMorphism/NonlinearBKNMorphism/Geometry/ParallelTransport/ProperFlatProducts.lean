import NonlinearBKNMorphism.Geometry.ParallelTransport.SmoothCompleteProducts

/-! # Proper flat holomorphic connections are smoothly complete -/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Y Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)
  (s : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)

local instance properFlatRealBase : NormedSpace ℝ B.model := NormedSpace.restrictScalars ℝ ℂ B.model
local instance properFlatRealTotal : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
local instance properFlatFiniteBase (b : B.carrier) :
    FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B.model) b) :=
  inferInstanceAs (FiniteDimensional ℂ B.model)

open ProperHorizontalLift

/-- For proper projections the full path continuation follows from the
explicit lifts with fixed vertical label in the pointwise charts. -/
theorem smoothComplete_of_proper (hs : P.HorizontalFor s) (proper : IsProperMap f) :
    SmoothComplete s := by
  letI : IsManifold 𝓘(ℝ,B.model) ∞ B.carrier := Submersion.underlyingRealManifold
  letI : IsManifold 𝓘(ℝ,X.model) ∞ X.carrier := Submersion.underlyingRealManifold
  intro γ smooth x hx
  let v := horizontalVelocity s γ
  have γc (t) (ht : t ∈ unitInterval) : ContinuousAt γ t := (smooth t ht).continuousAt
  let g : ℝ → B.carrier := fun t => γ ((Set.projIcc (0 : ℝ) 1 zero_le_one t).val)
  have g_eq (t : ℝ) (ht : t ∈ unitInterval) : g t = γ t := by
    unfold g
    simp [Set.projIcc_of_mem zero_le_one ht]
  have cg : Continuous g := by
    exact (continuousOn_iff_continuous_restrict.mp (fun t ht => (γc t ht).continuousWithinAt)).comp
      continuous_projIcc
  have comp : IsCompact (pathGraph f γ) := by
    have eq : pathGraph f γ = pathGraph f g := by
      ext r
      constructor <;> rintro ⟨ht,he⟩ <;> exact ⟨ht,by simpa only [g_eq r.1 ht] using he⟩
    rw [eq]
    exact compact_pathGraph f g proper cg
  apply complete_of_compact f γ v comp _ x hx
  intro q hq
  let i := q.2
  let e := P.chart i
  have src : q.2 ∈ e.source := P.center _
  let label (y : X.carrier) := (e y).2
  have tgt : (γ q.1,label q.2) ∈ e.target := by
    rw [← hq.2, ← P.projects i _ src]
    exact e.map_source src
  obtain ⟨W,V,oW,oV,hW,hV,sub⟩ := isOpen_prod_iff.mp e.open_target _ _ tgt
  have hn : γ ⁻¹' W ∈ 𝓝 q.1 := γc q.1 hq.1 (oW.mem_nhds hW)
  obtain ⟨r,hr,range⟩ := Metric.mem_nhds_iff.mp hn
  let ε := r / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  let N := (Metric.ball q.1 ε) ×ˢ (e.source ∩ label ⁻¹' V) ∩ pathGraph f γ
  have hN : N ∈ 𝓝[pathGraph f γ] q := by
    have fmem : label ⁻¹' V ∈ 𝓝 q.2 :=
      (P.label_mdiff src).continuousAt (oV.mem_nhds hV)
    exact inter_mem (mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (Metric.ball_mem_nhds _ hε) (inter_mem (e.open_source.mem_nhds src) fmem)))
      self_mem_nhdsWithin
  refine ⟨N,hN,ε,hε,?_⟩
  intro z hz t ht ht1
  let c (u : ℝ) := e.symm (γ u,label z.2)
  have h0 : c z.1 = z.2 := by
    change e.symm (γ z.1,(e z.2).2) = z.2
    rw [← hz.2.2,← P.projects i _ hz.1.2.1]
    exact e.left_inv hz.1.2.1
  refine ⟨c,h0,?_⟩
  intro u hu
  have hu01 : u ∈ unitInterval := ⟨hz.2.1.1.trans hu.1,hu.2.trans ht1⟩
  have hdist : u ∈ Metric.ball q.1 r := by
    have d₀ := Metric.mem_ball.mp hz.1.1
    have d₁ : dist u z.1 ≤ ε := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2, ht.2]
    apply Metric.mem_ball.mpr
    calc
      dist u q.1 ≤ dist u z.1 + dist z.1 q.1 := dist_triangle ..
      _ < r := by dsimp [ε] at *; linarith
  have huT : (γ u,label z.2) ∈ e.target := sub ⟨range hdist,hz.1.2.2⟩
  let d (b : B.carrier) := e.symm (b,label z.2)
  have hcd : c u = d (γ u) := rfl
  have dd : MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,X.model) d (γ u) :=
    (P.inverse i _ huT).comp (γ u) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have re : HasMFDerivAt 𝓘(ℝ,B.model) 𝓘(ℝ,X.model) d (γ u)
      ((mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,X.model) d (γ u)).restrictScalars ℝ) :=
    ⟨dd.continuousAt,dd.hasMFDerivAt.2.restrictScalars ℝ⟩
  have eq : (mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,X.model) d (γ u)).restrictScalars ℝ =
      ((s (c u)).val.toContinuousLinearMap.restrictScalars ℝ) := by
    apply ContinuousLinearMap.ext
    intro w
    exact hs i (γ u) (label z.2) huT w
  rw [eq] at re
  refine ⟨P.decode_proj_of_mem (i := i) (x := z.2) huT,?_⟩
  have der := ((smooth u hu01).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (re.comp u der).hasMFDerivWithinAt

/-- In particular one can construct horizontal product charts in the
proper case from the local holomorphic Frobenius charts alone. -/
def horizontalProducts_of_proper (hs : P.HorizontalFor s) (proper : IsProperMap f)
    (centers : ∀ b, CenterFiber X B Y f b) :
    HorizontalProducts X B Y f s B.carrier :=
  P.horizontalProducts_of_smoothComplete s hs (P.smoothComplete_of_proper s hs proper) centers

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
