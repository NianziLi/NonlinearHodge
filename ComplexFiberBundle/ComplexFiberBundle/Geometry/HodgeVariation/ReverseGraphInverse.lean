import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters
import ComplexFiberBundle.Geometry.HodgeVariation.FiberwiseHolomorphicComparison
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.VariationNonabelianHodgeStructure
open private projectionChart localComparisonInverse fiberPart comparisonTendsto from
  ComplexFiberBundle.Geometry.HodgeVariation.FiberwiseHolomorphicComparison

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n m k l : ℕ}

private theorem analytic_of_germ {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {x : E} (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    AnalyticAt ℂ f x := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let _ : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  let _ : IsScalarTower ℝ ℂ F := IsScalarTower.restrictScalars ℝ ℂ F
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
  exact differentiableOn_analyticOnNhd ho (fun y hy =>
    (show DifferentiableAt ℂ f y from hU hy).differentiableWithinAt) x hx

/-- On a charted pullback the comparison is over the identity, so one
can restrict its local inverse to the graph of the given projection. -/
private theorem product_inverse {a : Coord k × Coord l} {x : Coord n}
    {P : Coord n → Coord k} {F : Coord k × Coord l → Coord n}
    {J : Coord n → Coord k × Coord l}
    (hp : AnalyticAt ℂ P x) (sp : Function.Surjective (fderiv ℂ P x))
    (hf : AnalyticAt ℂ F a) (hj : AnalyticAt ℂ J x)
    (hF : F a = x) (hJ : J x = a) (ha : a.1 = P x)
    (ho : ∀ᶠ q in 𝓝 a, P (F q) = q.1)
    (hl : ∀ᶠ q in 𝓝 a, q.1 = a.1 → J (F q) = q)
    (hr : ∀ᶠ z in 𝓝 x, P z = P x → F (J z) = z ∧ (J z).1 = a.1) :
    ∃ H : Coord n → Coord k × Coord l, H x = a ∧ AnalyticAt ℂ H x ∧
      ∀ᶠ z in 𝓝 x, F (H z) = z ∧ (H z).1 = P z := by
  have ds : Function.Surjective (fderiv ℂ (Prod.fst : Coord k × Coord l → Coord k) a) := by
    rw [(hasFDerivAt_fst (𝕜:=ℂ)).fderiv]
    exact fun v => ⟨(v,0),rfl⟩
  obtain ⟨L,h₀,h₁,h₂⟩ := localComparisonInverse
    (φ:=id) contDiffAt_fst ds hp.contDiffAt sp hf.contDiffAt hF hJ hj.differentiableAt ho hl hr
  let i := fun z => (z,P z)
  have hi : AnalyticAt ℂ i x := analyticAt_id.prod hp
  have hix : i x = (x,a.1) := Prod.ext rfl ha.symm
  have ht := comparisonTendsto hi.continuousAt hix
  refine ⟨L ∘ i,?_,?_,?_⟩
  · rw [Function.comp_apply,hix,h₀]
  · exact (show AnalyticAt ℂ L (i x) by rw [hix]; exact analytic_of_germ h₁).comp hi
  · filter_upwards [ht.eventually h₂] with z hz
    exact hz rfl

/-- Reverse a holomorphic comparison given on a pullback germ. The two
inverse laws are required only on the central level sets. -/
theorem reverse_graph {P : Coord n → Coord k} {Q : Coord m → Coord l}
    {φ : Coord k → Coord l} {K : Coord n → Coord m} {G : Coord m × Coord k → Coord n}
    {x : Coord n} {y : Coord m}
    (hp : AnalyticAt ℂ P x) (sp : Function.Surjective (fderiv ℂ P x))
    (hq : AnalyticAt ℂ Q y) (sq : Function.Surjective (fderiv ℂ Q y))
    (hf : AnalyticAt ℂ φ (P x)) (he : Q y = φ (P x))
    (hg : AnalyticAt ℂ G (y,P x)) (hk : AnalyticAt ℂ K x)
    (h₀ : K x = y) (h₁ : G (y,P x) = x)
    (over : ∀ᶠ z in 𝓝 (y,P x), Q z.1 = φ z.2 → P (G z) = z.2)
    (left : ∀ᶠ z in 𝓝 x, P z = P x → G (K z,P x) = z ∧ Q (K z) = Q y)
    (right : ∀ᶠ z in 𝓝 y, Q z = Q y → K (G (z,P x)) = z) :
    ∃ H : Coord n → Coord m, H x = y ∧ AnalyticAt ℂ H x ∧
      ∀ᶠ z in 𝓝 x, Q (H z) = φ (P z) ∧ G (H z,P z) = z := by
  let W := Coord (m-l)
  obtain ⟨e,c,_,hy,hc,hd,_⟩ :=
    projectionChart (V:=W) hq.contDiffAt sq (by simp [W,Coord])
  let b := fiberPart e
  let a : Coord k × W := (P x,b y)
  let d : Coord k × W → Coord l × W := fun u => (φ u.1,u.2)
  have da : d a = c y := by rw [hc,he]
  have hda : d a ∈ c.target := da.symm ▸ c.map_source hy
  have ad : AnalyticAt ℂ d a :=
    ((show AnalyticAt ℂ φ a.1 from hf).comp analyticAt_fst).prod
      analyticAt_snd
  have ac : AnalyticAt ℂ c.symm (d a) := analytic_of_germ (by
    filter_upwards [c.open_target.mem_nhds hda] with v hv
    exact hd v hv)
  let B := c.symm ∘ d
  have ab : AnalyticAt ℂ B a := ac.comp ad
  have ba : B a = y := by unfold B; rw [Function.comp_apply,da,c.left_inv hy]
  have tb := comparisonTendsto ab.continuousAt ba
  have hn : ∀ᶠ u in 𝓝 a, Q (B u) = φ u.1 ∧ b (B u) = u.2 := by
    filter_upwards [ad.continuousAt.eventually_mem (c.open_target.mem_nhds hda)] with u hu
    have eq : c (B u) = d u := c.right_inv hu
    rw [hc] at eq
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  let i := fun u : Coord k × W => (B u,u.1)
  have ai : AnalyticAt ℂ i a := ab.prod analyticAt_fst
  have ia : i a = (y,P x) := Prod.ext ba rfl
  let F := G ∘ i
  let J := fun z => (P x,b (K z))
  have af : AnalyticAt ℂ F a := (show AnalyticAt ℂ G (i a) by rwa [ia]).comp ai
  have aj : AnalyticAt ℂ J x := analyticAt_const.prod ((b.analyticAt _).comp hk)
  have fa : F a = x := by unfold F; rw [Function.comp_apply,ia,h₁]
  have jx : J x = a := Prod.ext rfl (congrArg b h₀)
  have ho : ∀ᶠ u in 𝓝 a, P (F u) = u.1 := by
    filter_upwards [(comparisonTendsto ai.continuousAt ia).eventually over,hn] with u hu h
    exact hu h.1
  have hl : ∀ᶠ u in 𝓝 a, u.1 = a.1 → J (F u) = u := by
    filter_upwards [hn,tb.eventually right] with u hu hr
    intro h
    change u.1 = P x at h
    have eq : K (F u) = B u := by
      change K (G (B u,u.1)) = B u
      rw [h]
      exact hr (hu.1.trans ((congrArg φ h).trans he.symm))
    exact Prod.ext h.symm ((congrArg b eq).trans hu.2)
  have hr : ∀ᶠ z in 𝓝 x, P z = P x → F (J z) = z ∧ (J z).1 = a.1 := by
    filter_upwards [left,(comparisonTendsto hk.continuousAt h₀).eventually_mem
      (c.open_source.mem_nhds hy)] with z hz h
    intro hP
    obtain ⟨hG,hQ⟩ := hz hP
    have hj : d (J z) = c (K z) := by rw [hc,hQ,he]
    have hb : B (J z) = K z := by unfold B; rw [Function.comp_apply,hj,c.left_inv h]
    refine ⟨?_,rfl⟩
    change G (B (J z),P x) = z
    rwa [hb]
  obtain ⟨H,hH,hA,hI⟩ := product_inverse hp sp af aj fa jx rfl ho hl hr
  refine ⟨B ∘ H,by rw [Function.comp_apply,hH,ba],?_,?_⟩
  · exact (show AnalyticAt ℂ B (H x) by rwa [hH]).comp hA
  · filter_upwards [hI,(comparisonTendsto hA.continuousAt hH).eventually hn] with z hz h
    refine ⟨h.1.trans (congrArg φ hz.2),?_⟩
    change G (B (H z),P z) = z
    rw [← hz.2]
    exact hz.1

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
