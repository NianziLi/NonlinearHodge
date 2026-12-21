import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedStabilizerSpan
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedActionChartJets
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedIsometryRigidity
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedCartanProduct
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CompactPolarizedStabilizer
import NonlinearBKNMorphism.Geometry.KahlerFibrations.HolomorphicStripLimit
import NonlinearBKNMorphism.Geometry.KahlerFibrations.GeneralExponentialChart

import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedExponentialFixedPoint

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

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section ExponentialStrip
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]

open scoped Pointwise
open private expContinuous expMinus from NonlinearBKNMorphism.Algebra.LieTheory.CartanProductDifferentialRank

/-- An unbounded sequence in the compact directions with bounded imaginary
exponentials gives a convergent sequence of unit directions. -/
lemma imaginaryBound_of_escape (c : ExpChart G E) (K : Subgroup G) (hK : IsCompact (K : Set G))
    (escape : ∀ (B : Set G), IsCompact B →
      ∀ (X : ℕ → E) (t : ℕ → ℝ) (v : E),
      (∀ i, X i ∈ c.realLie K) → (∀ i, 0 ≤ t i) → Tendsto t atTop atTop →
      Tendsto X atTop (𝓝 v) → v ∈ c.realLie K →
      (∀ i, c.exp (Complex.I • (t i • X i)) ∈ B) →
      ∀ s : ℝ, c.exp (s • v) = 1) :
    imaginaryBound c K := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let D := compactLie c K hK
  intro B hB
  by_contra! hn
  choose W hW hb hw using (fun i : ℕ => hn (i : ℝ))
  have hw' (i) : 0 < ‖W i‖ := (Nat.cast_nonneg i).trans_lt (hw i)
  let t (i : ℕ) := ‖W i‖
  let X (i : ℕ) : E := (t i)⁻¹ • W i
  have htn : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun i => (hw i).le) tendsto_natCast_atTop_atTop
  have hXD (i : ℕ) : X i ∈ D := D.smul_mem _ (hW i)
  have hX (i : ℕ) : X i ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp only [X,t,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hw' i).le),
      inv_mul_cancel₀ (hw' i).ne']
  obtain ⟨v,hv,σ,hσ,hs⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hX
  have hD : v ∈ D := D.isClosed_of_finiteDimensional.mem_of_tendsto hs
    (Eventually.of_forall fun i => hXD (σ i))
  have he (i) : c.exp (Complex.I • ((t ∘ σ) i • (X ∘ σ) i)) ∈ B := by
    change c.exp (Complex.I • ((‖W (σ i)‖) • ((‖W (σ i)‖)⁻¹ • W (σ i)))) ∈ B
    rw [smul_inv_smul₀ (hw' _).ne']
    exact hb _
  have hsa := escape B hB _ _ _ (fun i => hXD (σ i)) (fun i => (hw' (σ i)).le)
    (htn.comp hσ.tendsto_atTop) hs hD he
  have ht : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
    have h0 := (show Continuous (fun s : ℝ => s • v) by fun_prop).tendsto 0
    rwa [zero_smul] at h0
  obtain ⟨s,h₁,h₂⟩ := ((ht.eventually (c.exp.open_source.mem_nhds c.zero_mem)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and self_mem_nhdsWithin).exists
  have hs0 : s ≠ 0 := (show 0 < s from h₂).ne'
  have eq : s • v = 0 :=
    c.exp.injOn h₁ c.zero_mem ((hsa s).trans c.exp_zero.symm)
  have hv0 := (smul_eq_zero.mp eq).resolve_left hs0
  simp [hv0] at hv

/-- A holomorphic probe of an imaginary one-parameter subgroup can be tested
on the two horizontal boundaries. Real translates are controlled by K. -/
lemma exponentialStrip {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ExpChart G E) (K : Subgroup G) (hK : IsCompact (K : Set G))
    (ha : ∀ (X : E) (z w : ℂ), c.exp ((z+w) • X) = c.exp (z • X) * c.exp (w • X))
    (B : Set G) (hB : IsCompact B)
    (X : ℕ → E) (t : ℕ → ℝ) (hX : ∀ i, X i ∈ c.realLie K)
    (ht : Tendsto t atTop atTop)
    (he : ∀ i, c.exp (Complex.I • (t i • X i)) ∈ B)
    (F : ℕ → ℂ → V) (hd : ∀ i, Differentiable ℂ (F i))
    (hb : ∀ R : Set G, IsCompact R → ∃ C : ℝ, ∀ i z,
      c.exp (z • X i) ∈ R → ‖F i z‖ ≤ C)
    (z : ℂ) : Tendsto (fun i => F i z - F i 0) atTop (𝓝 0) := by
  have decomp (i) (w : ℂ) :
      c.exp (w • X i) = c.exp (w.re • X i) * c.exp (Complex.I • (w.im • X i)) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) w.re,
      RCLike.real_smul_eq_coe_smul (K := ℂ) w.im,←smul_assoc,smul_eq_mul,
      mul_comm Complex.I,←ha]
    exact congrArg (fun x : ℂ => c.exp (x • X i)) (Complex.re_add_im w).symm
  refine tendsto_strip_difference F t ht hd ?_ ?_ z
  · obtain ⟨C,hC⟩ := hb ((K : Set G) * (B ∪ B⁻¹)) (hK.mul (hB.union hB.inv))
    refine ⟨C,?_⟩
    intro i w hw
    apply hC
    rw [decomp]
    refine ⟨_,hX i w.re,_,?_,rfl⟩
    rcases le_total 0 w.im with h | h
    · rw [abs_of_nonneg h] at hw
      rw [hw]
      exact Or.inl (he i)
    · rw [abs_of_nonpos h] at hw
      right
      change (c.exp (Complex.I • (w.im • X i)))⁻¹ ∈ B
      rw [← expMinus,← smul_neg,← neg_smul, hw]
      exact he i
  · intro i
    let g : ℝ → G := fun s => c.exp (Complex.I • (s • X i))
    have hg : Continuous g :=
      (expContinuous c).comp (continuous_const.smul (continuous_id.smul continuous_const))
    obtain ⟨C,hC⟩ := hb _ (hK.mul ((isCompact_Icc (a := -(t i)) (b := t i)).image hg))
    refine ⟨C,?_⟩
    intro w hw
    apply hC
    rw [decomp]
    exact ⟨_,hX i w.re,_,⟨w.im,abs_le.mp hw,rfl⟩,rfl⟩


end ExponentialStrip

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "I₀" => Icc (0:ℝ) 1
open private preferred from NonlinearBKNMorphism.Geometry.KahlerFibrations.KillingFieldTransport

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private lemma jet_as_mfderiv (A : PolarizedAction L (complexFrame G)) (p : Patch n Y)
    (y : Y) (he : p.dom = (chartAt (Coord n) y).target)
    (hp : ∀ u ∈ p.dom, p.param u = (chartAt (Coord n) y).symm u)
    (g : G.carrier) (hy : (A.act g).e y = y) :
    mfderiv 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (A.act g).e y =
      polarJet A p g (chartAt (Coord n) y y) := by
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
lemma fixedJetLimit (A : PolarizedAction L (complexFrame G))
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
      polarJet A p (c.exp (z • v)) u = ContinuousLinearMap.id ℂ (Coord n) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  have hzn : Tendsto (fun i => c.exp (z • X i)) atTop (𝓝 (c.exp (z • v))) :=
    (hol.continuous.tendsto _).comp (hv.const_smul z)
  have hyn := (p.hol u hu).continuousAt.tendsto.comp hxu
  have hout : (A.act (c.exp (z • v))).e (p.param u) = p.param u := by
    apply tendsto_nhds_unique ((A.cont.tendsto (c.exp (z • v),p.param u)).comp
      (hzn.prodMk_nhds hyn))
    exact hyn.congr' (Eventually.of_forall fun i => (hfix i z).symm)
  refine ⟨hout,?_⟩
  let F (i : ℕ) (w : ℂ) := polarJet A p (c.exp (w • X i)) (x i)
  have hhol (i : ℕ) : Differentiable ℂ (F i) := by
    have h : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,G.model) (fun w : ℂ => c.exp (w • X i)) := by
      intro w
      exact (hol _).comp w (mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_id.smul_const (X i)))
    exact polarJet_hol A p _ h (x i) (hx i) (hfix i)
  have huv : Tendsto (fun i => F i z) atTop (𝓝 (polarJet A p (c.exp (z • v)) u)) :=
    (polarJet_continuous A p _ _ hu hout).tendsto.comp (hzn.prodMk_nhds hxu)
  have hi : Tendsto (fun i => F i 0) atTop (𝓝 (ContinuousLinearMap.id ℂ (Coord n))) := by
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun i => ?_
    simp only [F,zero_smul,c.exp_zero,polarJet_one _ _ _ (hx i)]
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (huv.sub hi)
  refine exponentialStrip c K hK ha B hB X t hX ht he F hhol ?_ z
  intro R hR
  have hsub : insert u (range x) ⊆ p.dom := by
    rintro _ (h | ⟨i,rfl⟩)
    · exact h.symm ▸ hu
    · exact hx _
  obtain ⟨M,hM⟩ := polarJet_bound A p _ hxu.isCompact_insert_range hsub R hR
  exact ⟨M,fun i w hw => hM _ hw _ (Set.mem_insert_of_mem _ (mem_range_self i)) (hfix i w)⟩

/-- Properness along the imaginary directions follows by combining fixed
points of the real flows, the expanding strips and first jet rigidity. -/
theorem polarizedImaginaryBound (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (ha : ∀ (X : G.model) (z w : ℂ), c.exp ((z+w) • X) = c.exp (z • X) * c.exp (w • X)) :
    imaginaryBound c (polarizedStabilizer A om) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let K := polarizedStabilizer A om
  have hK : IsCompact (K : Set G.carrier) := compactInLieGroup A ho hL
  apply imaginaryBound_of_escape c K hK
  intro B hB X t v hX _ ht hv hvK he s
  apply A.faithful
  funext y
  change (A.act (c.exp (s • v))).e y = (A.act 1).e y
  rw [A.one]
  have hfix (i : ℕ) : ∃ z ∈ connectedComponent y, ∀ w : ℂ,
      (A.act (c.exp (w • X i))).e z = z :=
    exponential_fixed_point A ho hL c hd hol (X i) (hX i) y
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

/-- Matsushima splitting and maximal compactness on every connected component
of the group met by the subgroup of polarized isometries. -/
theorem maximalOnStabilizerComponents (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    let K := polarizedStabilizer A om
    ∃ hK : IsCompact (K : Set G.carrier), ∃ c : ExpChart G.carrier G.model,
      (∀ X, chartD G.model G.model c.exp 0 X = X) ∧
      MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp ∧
      IsCompl (compactLie c K hK) (imaginary (compactLie c K hK)) ∧
      IsProperMap (cartan c K hK) ∧
      (∀ a : K, connectedComponent (a : G.carrier) ⊆ range (cartan c K hK)) ∧
      (∀ H : Subgroup G.carrier, IsCompact (H : Set G.carrier) → K ≤ H →
        ∀ a : K, (H : Set G.carrier) ∩ connectedComponent (a : G.carrier) ⊆ K) ∧
      ((∀ g : G.carrier, ∃ a : K, g ∈ connectedComponent (a : G.carrier)) →
        IsMaximalCompact K) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : LocallyCompactSpace G.carrier := ChartedSpace.locallyCompactSpace G.model G.carrier
  let K := polarizedStabilizer A om
  have hK : IsCompact (K : Set G.carrier) := compactInLieGroup A ho hL
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  have hm := (contMDiff_mul 𝓘(ℂ,G.model) ∞ (G := G.carrier)).mdifferentiable (by simp)
  have hB := polarizedImaginaryBound A ho hL c hd hol ha
  have span := stabilizerSpans A ho hL hc c hd hol
  have hm' := compactCartanMaximum c K hK hm hol di span hB
  refine ⟨hK,c,hd,hol,⟨?_,codisjoint_iff.mpr span⟩,cartanProper c K hK hB,
    hm'.1,hm'.2,compactCartanMaximal c K hK hm hol di span hB⟩
  apply Submodule.disjoint_def.mpr
  rintro _ hZ ⟨W,hW,rfl⟩
  have hg : c.exp (Complex.I • W) ∈ K := by
    change ∀ t : ℝ, c.exp (t • (Complex.I • W)) ∈ K at hZ
    simpa only [one_smul] using hZ 1
  have hw := imaginaryZero c K hB K hK W hW hg
  change Complex.I • W = 0
  rw [hw,smul_zero]

theorem maximalCompactConnected [ConnectedSpace G.carrier]
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    IsMaximalCompact (polarizedStabilizer A om) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := maximalOnStabilizerComponents A ho hL hc
  exact h fun g => ⟨1,by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
