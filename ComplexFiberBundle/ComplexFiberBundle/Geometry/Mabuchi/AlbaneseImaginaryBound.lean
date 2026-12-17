import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseJets
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseStabilizer
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseActionFlow
import ComplexFiberBundle.Geometry.Mabuchi.CompactOpenImaginaryBound

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open private fixed_of_zero from
  ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedExponentialFixedPoint
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "I₀" => Icc (0:ℝ) 1
open private preferred from ComplexFiberBundle.Geometry.KahlerFibrations.KillingFieldTransport

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private lemma jet_as_mfderiv (A : Action n Y (complexFrame G)) (p : Patch n Y)
    (y : Y) (he : p.dom = (chartAt (Coord n) y).target)
    (hp : ∀ u ∈ p.dom, p.param u = (chartAt (Coord n) y).symm u)
    (g : G.carrier) (hy : (A.act g).e y = y) :
    mfderiv 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (A.act g).e y =
      actionJet A p g (chartAt (Coord n) y y) := by
  let e := chartAt (Coord n) y
  have hsrc : y ∈ e.source := mem_chart_source _ _
  have hpre (w : Y) (hw : w ∈ e.source) : reader p w = e w := by
    have hm : e w ∈ p.dom := he.symm ▸ e.map_source hw
    have h := (Classical.choose_spec (patchInverse p)).1 (e w) hm
    rw [hp _ hm,e.left_inv hw] at h
    exact h
  have hn : Tendsto ((A.act g).e ∘ e.symm) (𝓝 (e y)) (𝓝 y) := by
    have ht := (A.act g).e.continuous.continuousAt.comp (e.symm.continuousAt (e.map_source hsrc))
    simpa only [ContinuousAt,Function.comp_apply,e.left_inv hsrc,hy] using ht
  rw [mfderiv,ite_eq_left ((A.act g).hol y)]
  change fderivWithin ℂ (chartAt (Coord n) ((A.act g).e y) ∘ (A.act g).e ∘ e.symm)
    (range (id : Coord n → Coord n)) (e y) = _
  rw [hy,Set.range_id,fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [e.open_target.mem_nhds (e.map_source hsrc),
    hn (e.open_source.mem_nhds hsrc)] with u hu hu'
  change e ((A.act g).e (e.symm u)) = reader p ((A.act g).e (p.param u))
  rw [hp _ (he.symm ▸ hu)]
  exact (hpre _ hu').symm

omit [CompactSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
/-- For an escaping imaginary sequence with bounded images, the fixed
point jets on each complex line converge to the identity on the real axis. -/
lemma fixedJetLimit (A : Action n Y (complexFrame G))
    (c : ExpChart G.carrier G.model)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (ha : ∀ (X : G.model) (z w : ℂ), c.exp ((z+w) • X) = c.exp (z • X) * c.exp (w • X))
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (B : Set G.carrier) (hB : IsCompact B)
    (X : ℕ → G.model) (t : ℕ → ℝ) (v : G.model) (hX : ∀ i, X i ∈ c.realLie K)
    (ht : Tendsto t atTop atTop) (hv : Tendsto X atTop (𝓝 v))
    (he : ∀ i, c.exp (Complex.I • (t i • X i)) ∈ B)
    (p : Patch n Y) (x : ℕ → Coord n) (u : Coord n)
    (hx : ∀ i, x i ∈ p.dom) (hu : u ∈ p.dom) (hxu : Tendsto x atTop (𝓝 u))
    (hfix : ∀ i (z : ℂ), (A.act (c.exp (z • X i))).e (p.param (x i)) = p.param (x i))
    (z : ℂ) :
    (A.act (c.exp (z • v))).e (p.param u) = p.param u ∧
      actionJet A p (c.exp (z • v)) u = ContinuousLinearMap.id ℂ (Coord n) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  have hzn : Tendsto (fun i => c.exp (z • X i)) atTop (𝓝 (c.exp (z • v))) :=
    (hol.continuous.tendsto _).comp (hv.const_smul z)
  have hyn := (p.hol u hu).continuousAt.tendsto.comp hxu
  have hout : (A.act (c.exp (z • v))).e (p.param u) = p.param u := by
    apply tendsto_nhds_unique ((A.cont.tendsto (c.exp (z • v),p.param u)).comp
      (hzn.prodMk_nhds hyn))
    exact hyn.congr' (Eventually.of_forall fun i => (hfix i z).symm)
  refine ⟨hout,?_⟩
  let F (i : ℕ) (w : ℂ) := actionJet A p (c.exp (w • X i)) (x i)
  have hhol (i : ℕ) : Differentiable ℂ (F i) := by
    have h : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,G.model) (fun w : ℂ => c.exp (w • X i)) := by
      intro w
      exact (hol _).comp w (mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_id.smul_const (X i)))
    exact actionJet_hol A p _ h (x i) (hx i) (hfix i)
  have huv : Tendsto (fun i => F i z) atTop (𝓝 (actionJet A p (c.exp (z • v)) u)) :=
    (actionJet_continuous A p _ _ hu hout).tendsto.comp (hzn.prodMk_nhds hxu)
  have hi : Tendsto (fun i => F i 0) atTop (𝓝 (ContinuousLinearMap.id ℂ (Coord n))) := by
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun i => ?_
    simp only [F,zero_smul,c.exp_zero,actionJet_one _ _ _ (hx i)]
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (huv.sub hi)
  refine exponentialStrip c K hK ha B hB X t hX ht he F hhol ?_ z
  intro R hR
  have hsub : insert u (range x) ⊆ p.dom := by
    rintro _ (h | ⟨i,rfl⟩)
    · exact h.symm ▸ hu
    · exact hx _
  obtain ⟨M,hM⟩ := familyJetBound A.act A.cont p _ hxu.isCompact_insert_range hsub R hR
  exact ⟨M,fun i w hw => hM _ hw _ (Set.mem_insert_of_mem _ (mem_range_self i)) (hfix i w)⟩




/-- Each component has a common fixed point of the complex one-parameter
    subgroup whenever its real axis preserves the Kähler form. -/
theorem exponential_fixed_point (A : Action n Y (complexFrame G))
    (ho : Kahler om) (hA : ∀ X, A.rho X ∈ albaneseFields n Y) (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) (X : G.model)
    (hX : ∀ t : ℝ, pull (A.act (c.exp (t • X))) om = om) (y : Y) :
    ∃ z ∈ connectedComponent y, ∀ t : ℂ, (A.act (c.exp (t • X))).e z = z := by
  obtain ⟨F,hφ,hF⟩ := action_flow A c hd hol X

  obtain ⟨h,hh,hder⟩ := hamiltonianOfGenerator ho F
    (Z := A.rho X) (fun b x _ => by rw [hF])
    (fun t => by rw [hφ]; exact hX t)
    (by rw [hF]; exact hA X)
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  obtain ⟨z,hz,hmax⟩ := (isClosed_connectedComponent (x := y)).isCompact.exists_isMaxOn
    ⟨y,mem_connectedComponent⟩ hh.1.continuousOn
  obtain ⟨b,_,⟨x,hx,hxz⟩⟩ := smoothPatchCover (n := n) z
  have hm : IsLocalMax (h ∘ b.param) x := by
    have hz' : b.param x ∈ connectedComponent y := hxz.symm ▸ hz
    filter_upwards [(b.hol x hx).continuousAt (isOpen_connectedComponent.mem_nhds hz')] with u hu
    change h (b.param u) ≤ h (b.param x)
    rw [hxz]
    exact hmax hu
  have hzero : patchField (A.rho X) b x = 0 := by
    by_contra hv
    have hp := ((ho.1 b).2.2 x hx).2.2.1 _ hv
    rw [← hder b x hx,hm.fderiv_eq_zero] at hp
    exact (lt_irrefl _) hp
  refine ⟨z,hz,?_⟩
  intro t
  obtain ⟨E,he,hW⟩ := action_flow A c hd hol (t • X)
  have he0 : E.W b x = 0 := by
    rw [hW,map_smul,patch_csmul,hzero,smul_zero]
  have heq := fixed_of_zero E b x hx he0 1
  rw [he,hxz] at heq
  simpa only [one_smul] using heq

/-- Properness along the imaginary directions follows by combining fixed
points of the real flows, the expanding strips and first jet rigidity. -/
theorem albaneseImaginaryBound (A : Action n Y (complexFrame G))
    (ho : Kahler om) (hA : ∀ X, A.rho X ∈ albaneseFields n Y)
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (ha : ∀ (X : G.model) (z w : ℂ), c.exp ((z+w) • X) = c.exp (z • X) * c.exp (w • X)) :
    imaginaryBound c (stabilizer A om) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let K := stabilizer A om
  have hK : IsCompact (K : Set G.carrier) := stabilizer_compact A ho
  apply imaginaryBound_of_escape c K hK
  intro B hB X t v hX _ ht hv hvK he s
  apply A.faithful
  funext y
  change (A.act (c.exp (s • v))).e y = (A.act 1).e y
  rw [A.one]
  have hfix (i : ℕ) : ∃ z ∈ connectedComponent y, ∀ w : ℂ,
      (A.act (c.exp (w • X i))).e z = z :=
    exponential_fixed_point A ho hA c hd hol (X i) (hX i) y
  choose z hz hf using hfix
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  obtain ⟨a,haY,σ,hσ,hs⟩ := (isClosed_connectedComponent.isCompact).tendsto_subseq hz
  let e := chartAt (Coord n) a
  have hm : a ∈ e.source := mem_chart_source _ _
  obtain ⟨p,hp,hp'⟩ := preferred (n := n) a
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually (e.open_source.mem_nhds hm))
  let ψ := fun i => σ (i+N)
  have hψ : Tendsto ψ atTop atTop := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hu : Tendsto (z ∘ ψ) atTop (𝓝 a) := hs.comp (tendsto_add_atTop_nat N)
  have hy (i : ℕ) : z (ψ i) ∈ e.source := hN _ (Nat.le_add_left N i)
  let x := fun i => e (z (ψ i))
  have hx (i) : x i ∈ p.dom := hp.symm ▸ e.map_source (hy i)
  have haa : e a ∈ p.dom := hp.symm ▸ e.map_source hm
  have hu' : Tendsto x atTop (𝓝 (e a)) := (e.continuousAt hm).tendsto.comp hu
  have hf' (i) (w : ℂ) :
      (A.act (c.exp (w • X (ψ i)))).e (p.param (x i)) = p.param (x i) := by
    rw [hp' _ (hx i),show e.symm (x i) = z (ψ i) from e.left_inv (hy i)]
    exact hf _ _
  obtain ⟨h1,h2⟩ := fixedJetLimit A c hol ha K hK B hB (X ∘ ψ) (t ∘ ψ) v
    (fun i => hX _) (ht.comp hψ) (hv.comp hψ) (fun i => he _) p x (e a)
    hx haa hu' hf' (s : ℂ)
  have hsa : (s : ℂ) • v = s • v := (RCLike.real_smul_eq_coe_smul (K := ℂ) s v).symm
  rw [hsa,hp' _ haa,e.left_inv hm] at h1
  rw [hsa] at h2
  have hjet := (jet_as_mfderiv A p a hp hp' _ h1).trans h2
  exact isometry_rigid ho _ (hvK s) a h1 hjet y
    (by rw [←connectedComponent_eq haY]; exact mem_connectedComponent)


end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
