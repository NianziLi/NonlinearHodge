import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedIdentityRealForm
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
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

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section ExponentialStrip
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]

open scoped Pointwise
open private expContinuous expMinus from ComplexFiberBundle.Algebra.LieGroups.CartanProductDifferentialRank

/-- An unbounded sequence in the compact directions with bounded imaginary
exponentials gives a convergent sequence of unit directions. -/
private lemma boundForSet (B : Set G) (c : ExpChart G E) (K : Subgroup G) (hK : IsCompact (K : Set G))
    (escape : ∀ (X : ℕ → E) (t : ℕ → ℝ) (v : E),
      (∀ i, X i ∈ c.realLie K) → (∀ i, 0 ≤ t i) → Tendsto t atTop atTop →
      Tendsto X atTop (𝓝 v) → v ∈ c.realLie K →
      (∀ i, c.exp (Complex.I • (t i • X i)) ∈ B) →
      ∀ s : ℝ, c.exp (s • v) = 1) :
    ∃ M : ℝ, ∀ X ∈ c.realLie K, c.exp (Complex.I • X) ∈ B → ‖X‖ ≤ M := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let D := compactLie c K hK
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
  have hsa := escape _ _ _ (fun i => hXD (σ i)) (fun i => (hw' (σ i)).le)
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
private lemma mappedStrip {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (φ : G →* M) (hφ : Continuous φ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ExpChart G E) (K : Subgroup G) (hK : IsCompact (K : Set G))
    (ha : ∀ (X : E) (z w : ℂ), c.exp ((z+w) • X) = c.exp (z • X) * c.exp (w • X))
    (B : Set M) (hB : IsCompact B)
    (X : ℕ → E) (t : ℕ → ℝ) (hX : ∀ i, X i ∈ c.realLie K)
    (ht : Tendsto t atTop atTop)
    (he : ∀ i, φ (c.exp (Complex.I • (t i • X i))) ∈ B)
    (F : ℕ → ℂ → V) (hd : ∀ i, Differentiable ℂ (F i))
    (hb : ∀ R : Set M, IsCompact R → ∃ C : ℝ, ∀ i z,
      φ (c.exp (z • X i)) ∈ R → ‖F i z‖ ≤ C)
    (z : ℂ) : Tendsto (fun i => F i z - F i 0) atTop (𝓝 0) := by
  have decomp (i) (w : ℂ) :
      c.exp (w • X i) = c.exp (w.re • X i) * c.exp (Complex.I • (w.im • X i)) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) w.re,
      RCLike.real_smul_eq_coe_smul (K := ℂ) w.im,←smul_assoc,smul_eq_mul,
      mul_comm Complex.I,←ha]
    exact congrArg (fun x : ℂ => c.exp (x • X i)) (Complex.re_add_im w).symm
  refine tendsto_strip_difference F t ht hd ?_ ?_ z
  · obtain ⟨C,hC⟩ := hb ((φ '' (K : Set G)) * (B ∪ B⁻¹)) ((hK.image hφ).mul (hB.union hB.inv))
    refine ⟨C,?_⟩
    intro i w hw
    apply hC
    rw [decomp,map_mul]
    refine ⟨_,⟨_,hX i w.re,rfl⟩,_,?_,rfl⟩
    rcases le_total 0 w.im with h | h
    · rw [abs_of_nonneg h] at hw
      rw [hw]
      exact Or.inl (he i)
    · rw [abs_of_nonpos h] at hw
      right
      change (φ (c.exp (Complex.I • (w.im • X i))))⁻¹ ∈ B
      rw [← map_inv,← expMinus,← smul_neg,← neg_smul, hw]
      exact he i
  · intro i
    let g : ℝ → G := fun s => c.exp (Complex.I • (s • X i))
    have hg : Continuous g :=
      (expContinuous c).comp (continuous_const.smul (continuous_id.smul continuous_const))
    obtain ⟨C,hC⟩ := hb _ ((hK.mul ((isCompact_Icc (a := -(t i)) (b := t i)).image hg)).image hφ)
    refine ⟨C,?_⟩
    intro w hw
    apply hC
    rw [decomp]
    exact ⟨_,⟨_,hX i w.re,_,⟨w.im,abs_le.mp hw,rfl⟩,rfl⟩,rfl⟩


end ExponentialStrip

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

open OrbitLimits

def familyJet {M : Type} (a : M → Bihol n Y) (p : Patch n Y) (m : M)
    (x : Coord n) := fderiv ℂ (fun z => reader p ((a m).e (p.param z))) x

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
private lemma familyJetContinuous {M : Type} [TopologicalSpace M] (a : M → Bihol n Y)
    (ha : Continuous (fun t : M × Y => (a t.1).e t.2)) (p : Patch n Y) (m : M) (x : Coord n)
    (hx : x ∈ p.dom) (hf : (a m).e (p.param x) = p.param x) :
    ContinuousAt (fun t : M × Coord n => ‖familyJet a p t.1 t.2‖) (m,x) := by
  let v := fun t : M × Coord n => (a t.1).e (p.param t.2)
  let f := fun (k : M) (z : Coord n) => reader p ((a k).e (p.param z))
  have hv (t : M × Coord n) (ht : t.2 ∈ p.dom) : ContinuousAt v t :=
    (ha.tendsto (t.1,p.param t.2)).comp ((continuous_fst.tendsto t).prodMk_nhds
      ((p.hol _ ht).continuousAt.tendsto.comp (continuous_snd.tendsto t)))
  have hm : v (m,x) ∈ chartSet p := by
    change (a m).e (p.param x) ∈ chartSet p
    rw [hf]
    exact ⟨x,hx,rfl⟩
  have hnear : ∀ᶠ t in 𝓝 (m,x), t.2 ∈ p.dom ∧ v t ∈ chartSet p :=
    ((continuous_snd.tendsto (m,x)).eventually (p.openDom.mem_nhds hx)).and
      ((hv (m,x) hx).tendsto.eventually (p.openImage.mem_nhds hm))
  have dh (t : M × Coord n) (ht : t.2 ∈ p.dom ∧ v t ∈ chartSet p) :
      DifferentiableAt ℂ (f t.1) t.2 :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((readSpec p ht.2).2.2.comp (f := (a t.1).e ∘ p.param) t.2
        (((a t.1).hol _).comp t.2 (p.hol t.2 ht.1)))
  have hj : SpatialJets (0+1) f (m,x) := by
    apply holomorphicJets
    filter_upwards [hnear] with t ht
    exact ⟨(readSpec p ht.2).2.2.continuousAt.comp (hv t ht.1),dh t ht⟩
  have h : ContinuousAt (fun t : M × Coord n => fderiv ℝ (f t.1) t.2) (m,x) := hj.diff
  apply h.norm.congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  rw [((dh t ht).hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] in
theorem familyJetBound {M : Type} [TopologicalSpace M] (a : M → Bihol n Y)
    (ha : Continuous (fun t : M × Y => (a t.1).e t.2)) (p : Patch n Y)
    (s : Set (Coord n)) (hs : IsCompact s) (hd : s ⊆ p.dom) (B : Set M) (hB : IsCompact B) :
    ∃ C : ℝ, ∀ g ∈ B, ∀ x ∈ s, (a g).e (p.param x) = p.param x →
      ‖familyJet a p g x‖ ≤ C := by
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let S := {t : B × s | (a t.1.val).e (p.param t.2.val) = p.param t.2.val}
  have hg : Continuous (fun t : B × s => t.1.val) := continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun t : B × s => t.2.val) := continuous_subtype_val.comp continuous_snd
  have hy : Continuous (fun t : B × s => p.param t.2.val) :=
    continuous_iff_continuousAt.mpr fun t =>
      (p.hol _ (hd t.2.property)).continuousAt.comp (f := fun t : B × s => t.2.val)
        (hx.continuousAt (x := t))
  have hS : IsCompact S := (isClosed_eq (ha.comp (hg.prodMk hy)) hy).isCompact
  let J := fun t : B × s => ‖familyJet a p t.1.val t.2.val‖
  have hJ : ContinuousOn J S := by
    intro t ht
    have H := familyJetContinuous a ha p t.1.val t.2.val (hd t.2.property) ht
    exact (H.comp (f := fun t : B × s => (t.1.val,t.2.val))
      (hg.prodMk hx).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := hS.bddAbove_image hJ
  refine ⟨C,fun g hg' x hx' h => hC ?_⟩
  exact ⟨(⟨g,hg'⟩,⟨x,hx'⟩),h,rfl⟩

open private preferred from ComplexFiberBundle.Geometry.KahlerFibrations.KillingFieldTransport
open private jet_as_mfderiv from ComplexFiberBundle.Geometry.KahlerFibrations.MaximalPolarizedStabilizer

omit [CompactSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
/-- For an escaping imaginary sequence with bounded images, the fixed
point jets on each complex line converge to the identity on the real axis. -/
private lemma mappedJetLimit (A : PolarizedAction L (complexFrame G))
    {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (φ : G.carrier →* M) (hφ : Continuous φ)
    (a : M → Bihol n Y) (hact : Continuous (fun t : M × Y => (a t.1).e t.2))
    (heq : ∀ g, a (φ g) = A.act g)
    (c : ExpChart G.carrier G.model)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (ha : ∀ (X : G.model) (z w : ℂ), c.exp ((z+w) • X) = c.exp (z • X) * c.exp (w • X))
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (B : Set M) (hB : IsCompact B)
    (X : ℕ → G.model) (t : ℕ → ℝ) (v : G.model) (hX : ∀ i, X i ∈ c.realLie K)
    (ht : Tendsto t atTop atTop) (hv : Tendsto X atTop (𝓝 v))
    (he : ∀ i, φ (c.exp (Complex.I • (t i • X i))) ∈ B)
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
  refine mappedStrip φ hφ c K hK ha B hB X t hX ht he F hhol ?_ z
  intro R hR
  have hsub : insert u (range x) ⊆ p.dom := by
    rintro _ (h | ⟨i,rfl⟩)
    · exact h.symm ▸ hu
    · exact hx _
  obtain ⟨M,hM⟩ := familyJetBound a hact p _ hxu.isCompact_insert_range hsub R hR
  refine ⟨M,fun i w hw => ?_⟩
  have H := hM _ hw _ (Set.mem_insert_of_mem _ (mem_range_self i))
  rw [heq] at H
  have h := H (hfix i w)
  unfold familyJet at h
  rw [heq] at h
  exact h

/-- Properness along the imaginary directions follows by combining fixed
points of the real flows, the expanding strips and first jet rigidity. -/
theorem compactActionImaginaryBound (A : PolarizedAction L (complexFrame G))
    {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (φ : G.carrier →* M) (hφ : Continuous φ)
    (a : M → Bihol n Y) (hact : Continuous (fun t : M × Y => (a t.1).e t.2))
    (heq : ∀ g, a (φ g) = A.act g)
    (ho : Kahler om) (hL : InChernClass L om)
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (ha : ∀ (X : G.model) (z w : ℂ), c.exp ((z+w) • X) = c.exp (z • X) * c.exp (w • X)) :
    ∀ B : Set M, IsCompact B → ∃ R : ℝ, ∀ X ∈ c.realLie (polarizedStabilizer A om),
      φ (c.exp (Complex.I • X)) ∈ B → ‖X‖ ≤ R := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let K := polarizedStabilizer A om
  have hK : IsCompact (K : Set G.carrier) := compactInLieGroup A ho hL
  intro B hB
  apply boundForSet (φ ⁻¹' B) c K hK
  intro X t v hX _ ht hv hvK he s
  apply A.faithful
  funext y
  change (A.act (c.exp (s • v))).e y = (A.act 1).e y
  rw [A.one]
  have hfix (i : ℕ) : ∃ z ∈ connectedComponent y, ∀ w : ℂ,
      (A.act (c.exp (w • X i))).e z = z :=
    exponential_fixed_point A ho hL c hd hol (X i) (hX i) y
  choose z hz hf using hfix
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let fam := a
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
  obtain ⟨h1,h2⟩ := mappedJetLimit A φ hφ fam hact heq c hol ha K hK B hB (X ∘ ψ) (t ∘ ψ) v
    (fun i => hX _) (ht.comp hψ) (hv.comp hψ) (fun i => he _) p x (e a)
    hx haa hu' hf' (s : ℂ)
  have hsa : (s : ℂ) • v = s • v := (RCLike.real_smul_eq_coe_smul (K := ℂ) s v).symm
  rw [hsa,hp' _ haa,e.left_inv hm] at h1
  rw [hsa] at h2
  have hjet := (jet_as_mfderiv A p a hp hp' _ h1).trans h2
  exact isometry_rigid ho _ (hvK s) a h1 hjet y
    (by rw [←connectedComponent_eq haY]; exact mem_connectedComponent)


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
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

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open scoped Pointwise

/-- Properness on the identity component in any ambient topological
group whose action agrees and has joint continuity. -/
theorem identityActionProper (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r)
    {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [CompactlyCoherentSpace M]
    (φ : G.carrier →* M) (hφ : Continuous φ)
    (a : M → Bihol n Y) (hact : Continuous (fun t : M × Y => (a t.1).e t.2))
    (heq : ∀ g, a (φ g) = A.act g) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    IsProperMap (fun g : (identityManifold G).carrier => φ (Subtype.val g)) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  let _ : LocallyCompactSpace G.carrier := ChartedSpace.locallyCompactSpace G.model G.carrier
  let K := polarizedStabilizer A om
  have hK : IsCompact (K : Set G.carrier) := compactInLieGroup A ho hL
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  have hm := (contMDiff_mul 𝓘(ℂ,G.model) ∞ (G := G.carrier)).mdifferentiable (by simp)
  have bnd := compactActionImaginaryBound A φ hφ a hact heq ho hL c hd hol ha
  have hB := polarizedImaginaryBound A ho hL c hd hol ha
  have span := stabilizerSpans A ho hL hc c hd hol
  have cov : connectedComponent (1 : G.carrier) ⊆ range (cartan c K hK) :=
    (compactCartanMaximum c K hK hm hol di span hB).1 1
  let N := identitySubgroup G
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hφ.comp continuous_subtype_val,?_⟩
  intro B hcomp
  obtain ⟨R,hR⟩ := bnd (B * (φ '' (K : Set G.carrier))) (hcomp.mul (hK.image hφ))
  apply (Topology.IsInducing.isCompact_iff (f := (Subtype.val : N → G.carrier)) ⟨rfl⟩).mpr
  have eq : Subtype.val '' ((fun g : ↥N => φ g.val) ⁻¹' B) =
      (φ ⁻¹' B) ∩ connectedComponent (1 : G.carrier) := by
    ext g
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨hu,u.property⟩
    · rintro ⟨hg,hn⟩
      exact ⟨⟨g,hn⟩,hg,rfl⟩
  change IsCompact (Subtype.val '' ((fun g : ↥N => φ g.val) ⁻¹' B))
  rw [eq]
  let D := compactLie c K hK
  have hp := ((isCompact_closedBall (0 : D) R).prod (isCompact_univ (X := ↥K))).image
    (cartanProper c K hK hB).continuous
  apply hp.of_isClosed_subset ((hcomp.isClosed.preimage hφ).inter isClosed_connectedComponent)
  rintro g ⟨hg,hn⟩
  obtain ⟨⟨X,k⟩,rfl⟩ := cov hn
  refine ⟨(X,k),⟨?_,mem_univ _⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply hR _ X.property
  refine ⟨_,hg,_,⟨(k : G.carrier)⁻¹,K.inv_mem k.property,rfl⟩,?_⟩
  exact (map_mul φ (cartan c K hK (X,k)) (k.val)⁻¹).symm.trans
    (congrArg φ (mul_inv_cancel_right (c.exp (Complex.I • X.val)) k.val))

/-- Closedness is relative to all automorphisms in their compact-open
topology, and the compact-open and Lie topologies on the identity
component agree. -/
theorem identityActionClosed (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    let v := fun g : (identityManifold G).carrier => underlyingMap (A.act (Subtype.val g))
    IsEmbedding v ∧ ∀ b : Bihol n Y, underlyingMap b ∈ closure (range v) →
      ∃ g : (identityManifold G).carrier, A.act (Subtype.val g) = b := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let _ : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let M : Subgroup (Bihol n Y) := ⊤
  let ρ := evalGroup M
  let _ := actionTopology ρ
  let _ := action_topologicalGroup ρ
  let _ := actionHausdorff M
  let _ : SecondCountableTopology M := (action_inducing ρ).secondCountableTopology
  let φ : G.carrier →* M :=
    { toFun g := ⟨A.act g,Subgroup.mem_top _⟩
      map_one' := Subtype.ext (bihol_ext A.one)
      map_mul' g h := Subtype.ext (bihol_ext (A.mul g h)) }
  have hφ : Continuous φ :=
    (action_inducing ρ).continuous_iff.mpr
      (ContinuousMap.continuous_of_continuous_uncurry (actionMap ρ ∘ φ) A.cont)
  let j := fun g : (identityManifold G).carrier => φ (Subtype.val g)
  have hj : IsProperMap j :=
    identityActionProper A ho hL hc φ hφ Subtype.val (action_continuous ρ) (fun _ => rfl)
  have inj : Function.Injective j := by
    intro u v huv
    exact Subtype.ext (A.faithful (congrArg (fun b : M => fun y => b.val.e y) huv))
  have hclosed := IsClosedEmbedding.of_continuous_injective_isClosedMap
    hj.continuous inj hj.isClosedMap
  constructor
  · change IsEmbedding (actionMap ρ ∘ j)
    exact ⟨(action_inducing ρ).comp hclosed.isInducing,
      fun _ _ h => Subtype.ext (A.faithful (funext fun y => DFunLike.congr_fun h y))⟩
  · intro b hb
    let u : M := ⟨b,Subgroup.mem_top _⟩
    have hu : u ∈ closure (range j) := by
      rw [(action_inducing ρ).closure_eq_preimage_closure_image,← Set.range_comp]
      exact hb
    rw [hclosed.isClosed_range.closure_eq] at hu
    obtain ⟨g,hg⟩ := hu
    exact ⟨g,congrArg Subtype.val hg⟩


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
