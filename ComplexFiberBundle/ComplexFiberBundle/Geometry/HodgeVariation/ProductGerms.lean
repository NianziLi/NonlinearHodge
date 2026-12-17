import ComplexFiberBundle.Geometry.HodgeVariation.ChangeCentralIdentification
import ComplexFiberBundle.Geometry.HodgeVariation.CompactProductComparison
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeInverse

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion DiskMotion.LocalDirections TrimmedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation

variable {X Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] {A : Type*} {V : A → Set Z} {ι : Type}
  {D : CurveDisks X ι}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]


namespace ProductComparison

/-- Joint coordinate descriptions of an induced map and its inverse.
The inverse is holomorphic in the source parameter and the target
coordinate on a neighborhood of the pullback. -/
def Corresponds (c : OpenPartialHomeomorph (W × Z) (W × ℂ))
    (d : OpenPartialHomeomorph (B × X) (B × ℂ)) (t : W → B) (e : W → Z ≃ₜ X)
    (z : Z) : Prop :=
  (0,z) ∈ c.source ∧ (t 0,e 0 z) ∈ d.source ∧
  (∃ a : W × ℂ → ℂ, AnalyticAt ℂ a (c (0,z)) ∧
    ∀ᶠ q : W × Z in 𝓝 (0,z), (d (t q.1,e q.1 q.2)).2 = a (c q)) ∧
  ∃ b : W × ℂ → ℂ, AnalyticAt ℂ b (0,(d (t 0,e 0 z)).2) ∧
    ∀ᶠ q : W × X in 𝓝 (0,e 0 z),
      (c (q.1,(e q.1).symm q.2)).2 = b (q.1,(d (t q.1,q.2)).2)

variable [CompactSpace X] [T2Space X] [Nonempty X] [CompactSpace Z] [T2Space Z]
  [Fintype ι] [FiniteDimensional ℂ W] [FiniteDimensional ℂ B]

set_option maxHeartbeats 2400000
theorem glue_products (L : DiskFamily D W (W × Z)) (N : DiskFamily D B (B × X))
    (f : Z ≃ₜ X) (hp : L.p = Prod.fst) (hq : N.p = Prod.fst)
    (hm : ∀ x, L.m x = (0,f.symm x)) (hn : ∀ x, N.m x = (0,x))
    {s : W → Unknown ι B} (hs : s 0 = 0) (ha : AnalyticAt ℂ s 0)
    (hmatch : ∀ᶠ t in 𝓝 0, D.tangentAtlas.Matches L.trans (fun i j => N.trans j i) t (s t)) :
    let t := fun u => (s u).2
    ∃ e : W → Z ≃ₜ X, e 0 = f ∧
      (∀ z, ContinuousAt (fun q : W × Z => e q.1 q.2) (0,z)) ∧
      (∀ x, ContinuousAt (fun q : W × X => (e q.1).symm q.2) (0,x)) ∧
      ∀ z i, f z ∈ (D.d i).inner (1/4) → Corresponds (L.E i) (N.E i) t e z := by
  have hl : Function.Injective L.m := by
    intro x y he
    rw [hm,hm] at he
    exact f.symm.injective (congrArg Prod.snd he)
  have hr : Function.Injective N.m := by
    intro x y he
    rw [hn,hn] at he
    exact congrArg Prod.snd he
  obtain ⟨H,G,h₀,hH,hG,hF,hI⟩ := L.relative_inverse N hs ha hmatch hl hr
  let t := fun u => (s u).2
  have ht : AnalyticAt ℂ t 0 := analyticAt_snd.comp ha
  have ht₀ : t 0 = 0 := congrArg Prod.snd hs
  have h₁ (z : Z) : L.m (f z) = (0,z) := by rw [hm,f.symm_apply_apply]
  have h₂ (z : Z) : H (0,z) = (t 0,f z) := by rw [← h₁ z,(h₀ _).1,hn,ht₀]
  have hh (z : Z) := hH (f z)
  simp only [h₁,hq,hp] at hh
  simp only [hn,hq,hp] at hG
  obtain ⟨e,he,hc,hc',hu⟩ := nearby
    (ht.eventually_analyticAt.mono fun _ hv => hv.continuousAt) f H G h₂ hh
    (fun x => by rw [ht₀]; exact hG x)
  refine ⟨e,he,hc,hc',?_⟩
  intro z i hz
  change Corresponds (L.E i) (N.E i) t e z
  have hz' := DiskFamily.inner_large (DiskFamily.inner_up hz)
  have hm' := L.mem i _ hz'
  have hn' := N.mem i _ hz'
  rw [h₁] at hm'
  rw [hn] at hn'
  refine ⟨hm',by rw [he,ht₀]; exact hn',?_,?_⟩
  · refine ⟨Prod.snd ∘ liftChart s i,?_,?_⟩
    · have hw : ‖D.e i (f z)‖ < 1 := mem_ball_zero_iff.mp
        (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hz.2)
      rw [← h₁ z,L.center _ _ hz']
      exact analyticAt_snd.comp (liftChart_analytic ha _ hw)
    · have hl' := hF _ _ hz
      rw [h₁] at hl'
      filter_upwards [hl',(continuousAt_fst (p := ((0:W),z))).eventually hu,
        (L.E i).open_source.mem_nhds hm'] with q hq' hq'' hsource
      rw [← hq''.1 q.2,hq'.2]
      change TrimmedAtlas.corrected (s (L.p q)) i (L.E i q).2 =
        TrimmedAtlas.corrected (s (L.E i q).1) i (L.E i q).2
      rw [L.fst i q hsource]
  · obtain ⟨a,_,hg,hb⟩ := hI i
    let Q := fun w : W × X => (w.1,t w.1,w.2)
    have hq₀ : Q (0,f z) = (0,N.m (f z)) := by simp [Q,ht₀,hn]
    have hq' : ContinuousAt Q (0,f z) :=
      continuousAt_fst.prodMk ((ht.continuousAt.comp (f := Prod.fst) (x := (0,f z)) continuousAt_fst).prodMk continuousAt_snd)
    have hy := hb _ hz
    rw [← hq₀] at hy
    have hq'' : ∀ᶠ w in 𝓝 ((0:W),f z), (w.1,(N.E i (t w.1,w.2)).2) ∈ a.target ∧
        L.E i (G (Q w)) = a.symm (w.1,(N.E i (t w.1,w.2)).2) := by
      filter_upwards [hq'.eventually hy] with w hw
      have ha' := hw (by rw [hq])
      exact ⟨ha'.1,ha'.2.2⟩
    refine ⟨Prod.snd ∘ a.symm,?_,?_⟩
    · rw [he]
      have hv := hq''.self_of_nhds.1
      have hg' := (hg _ (a.map_target hv)).2
      rw [a.right_inv hv] at hg'
      exact analyticAt_snd.comp hg'
    · rw [he]
      filter_upwards [hq'',(continuousAt_fst (p := ((0:W),f z))).eventually hu] with w hw hw'
      rw [← hw'.2 w.2]
      exact congrArg Prod.snd hw.2

end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end



noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion DiskMotion.LocalDirections TrimmedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation

variable {X Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] {A : Type*} {V : A → Set Z} {ι : Type}
  {D : CurveDisks X ι}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]


namespace ProductComparison

omit [ChartedSpace ℂ X] [NormedSpace ℂ B] in
theorem Corresponds.rewrite
    {c : OpenPartialHomeomorph (W × Z) (W × ℂ)}
    {d : OpenPartialHomeomorph (B × X) (B × ℂ)}
    {t : W → B} {e : W → Z ≃ₜ X} {z : Z}
    {φ ψ : OpenPartialHomeomorph ℂ ℂ}
    (h : Corresponds (c.trans ((OpenPartialHomeomorph.refl W).prod φ))
      (d.trans ((OpenPartialHomeomorph.refl B).prod ψ)) t e z)
    (ht : ContinuousAt t 0)
    (he : ContinuousAt (fun q : W × Z => e q.1 q.2) (0,z))
    (hi : ContinuousAt (fun q : W × X => (e q.1).symm q.2) (0,e 0 z))
    (hφ : AnalyticAt ℂ φ (c (0,z)).2)
    (hiφ : AnalyticAt ℂ φ.symm (φ (c (0,z)).2))
    (hψ : AnalyticAt ℂ ψ (d (t 0,e 0 z)).2)
    (hiψ : AnalyticAt ℂ ψ.symm (ψ (d (t 0,e 0 z)).2)) :
    Corresponds c d t e z := by
  rcases h with ⟨hc,hd,⟨a,ha,ha'⟩,b,hb,hb'⟩
  have hc' : (c (0,z)).2 ∈ φ.source := hc.2.2
  have hd' : (d (t 0,e 0 z)).2 ∈ ψ.source := hd.2.2
  refine ⟨hc.1,hd.1,?_,?_⟩
  · let u := fun q : W × ℂ => (q.1,φ q.2)
    have hu : AnalyticAt ℂ u (c (0,z)) := analyticAt_fst.prod (hφ.comp analyticAt_snd)
    have ha₀ : a (u (c (0,z))) = ψ (d (t 0,e 0 z)).2 := ha'.self_of_nhds.symm
    refine ⟨ψ.symm ∘ a ∘ u,hiψ.comp_of_eq (ha.comp (f := u) hu) ha₀,?_⟩
    have hg : ContinuousAt (fun q : W × Z => (d (t q.1,e q.1 q.2)).2) (0,z) :=
      ((d.continuousAt hd.1).comp (f := fun q : W × Z => (t q.1,e q.1 q.2))
        ((ht.comp (f := Prod.fst) (x := (0,z)) continuousAt_fst).prodMk he)).snd
    filter_upwards [ha',hg.eventually (ψ.open_source.mem_nhds hd')] with q hq hq'
    exact (ψ.left_inv hq').symm.trans (congrArg ψ.symm hq)
  · let u := fun q : W × ℂ => (q.1,ψ q.2)
    have hu : AnalyticAt ℂ u (0,(d (t 0,e 0 z)).2) :=
      analyticAt_fst.prod (hψ.comp_of_eq (analyticAt_snd (p := ((0:W),(d (t 0,e 0 z)).2))) rfl)
    have hb₀ : b (u (0,(d (t 0,e 0 z)).2)) = φ (c (0,z)).2 := by
      have h := hb'.self_of_nhds
      change φ (c (0,(e 0).symm (e 0 z))).2 = _ at h
      rw [(e 0).symm_apply_apply] at h
      exact h.symm
    refine ⟨φ.symm ∘ b ∘ u,hiφ.comp_of_eq (hb.comp (f := u) hu) hb₀,?_⟩
    have hg : Tendsto (fun q : W × X => (q.1,(e q.1).symm q.2)) (𝓝 (0,e 0 z)) (𝓝 (0,z)) :=
      by simpa only [Homeomorph.symm_apply_apply] using (continuousAt_fst.prodMk hi).tendsto
    have hk := (c.continuousAt hc.1).snd.tendsto.comp hg
    filter_upwards [hb',hk.eventually (φ.open_source.mem_nhds hc')] with q hq hq'
    exact (φ.left_inv hq').symm.trans (congrArg φ.symm hq)

end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
