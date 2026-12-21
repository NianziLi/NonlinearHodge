import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTensionInSheets

/-! A real involution fixing the compact subgroup pointwise and reflecting
the imaginary tangent space descends to point symmetries for any invariant
quotient metric. -/

noncomputable section
open Filter Set NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open ComplexFiberBundle.Algebra.LieGroups
open CompactRealFormMetricDescent
namespace NzLean.NonlinearHarmonicMetrics.Definition515

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open TopologicalSpace
section Chain
private theorem smoothInCharts (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (D F : Type*) [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace D M] [ChartedSpace F N] (f : M → N) (x : M)
    (hf : ContMDiffAt 𝓘(𝕜,D) 𝓘(𝕜,F) ∞ f x) :
    ContDiffAt 𝕜 ∞ (fun z : D => chartAt F (f x) (f ((chartAt D x).symm z)))
      (chartAt D x x) := by
  rw [contMDiffAt_iff] at hf
  exact hf.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z,rfl⟩)

variable (D F H : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace D M] [ChartedSpace F N] [ChartedSpace H P]

private theorem chartDifferential_comp (f : M → N) (g : N → P) (x : M)
    (hf : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,H) ∞ g (f x)) :
    chartDifferential D H (g ∘ f) x =
      (chartDifferential F H g (f x)).comp (chartDifferential D F f x) := by
  let d := chartAt D x
  let e := chartAt F (f x)
  let p := chartAt H (g (f x))
  let A := fun z : D => e (f (d.symm z))
  let B := fun z : F => p (g (e.symm z))
  have hx : x ∈ d.source := mem_chart_source D x
  have hy : f x ∈ e.source := mem_chart_source F (f x)
  have hA : HasFDerivAt A (chartDifferential D F f x) (d x) :=
    ((smoothInCharts ℝ D F f x hf).differentiableAt (by decide)).hasFDerivAt
  have hAx : A (d x) = e (f x) := by
    unfold A
    rw [d.left_inv hx]
  have hB : HasFDerivAt B (chartDifferential F H g (f x)) (A (d x)) := by
    rw [hAx]
    exact ((smoothInCharts ℝ F H g (f x) hg).differentiableAt (by decide)).hasFDerivAt
  have ht : Tendsto (fun z : D => f (d.symm z)) (𝓝 (d x)) (𝓝 (f x)) := by
    have t := (hf.continuousAt.tendsto)
    have s := (d.symm.continuousAt (d.map_source hx)).tendsto
    rw [d.left_inv hx] at s
    exact t.comp s
  have he : (fun z : D => p (g (f (d.symm z)))) =ᶠ[𝓝 (d x)] B ∘ A := by
    filter_upwards [ht.eventually (e.open_source.mem_nhds hy)] with z hz
    change p (g (f (d.symm z))) = p (g (e.symm (e (f (d.symm z)))))
    rw [e.left_inv hz]
  exact ((hB.comp (d x) hA).congr_of_eventuallyEq he).fderiv

private theorem chartDifferential_id (x : M) :
    chartDifferential D D (id : M → M) x = ContinuousLinearMap.id ℝ D := by
  let d := chartAt D x
  have hx : x ∈ d.source := mem_chart_source D x
  have hd : HasFDerivAt (fun z : D => d (d.symm z))
      (ContinuousLinearMap.id ℝ D) (d x) := by
    apply (hasFDerivAt_id (𝕜 := ℝ) (d x)).congr_of_eventuallyEq
    filter_upwards [d.open_target.mem_nhds (d.map_source hx)] with z hz
    exact d.right_inv hz
  exact hd.fderiv
end Chain

private theorem quotientT2 {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] (K : Subgroup G) [CompactSpace K] : T2Space (G ⧸ K) := by
  have hc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hp : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ K) :=
    QuotientGroup.isOpenQuotientMap_mk
  rw [t2_iff_isClosed_diagonal,← (hp.prodMap hp).isQuotientMap.isCoinducing.isClosed_preimage]
  have he : Prod.map (QuotientGroup.mk : G → G ⧸ K) (QuotientGroup.mk : G → G ⧸ K)
      ⁻¹' (Set.diagonal (G ⧸ K)) =
      (fun z : G × G => z.1⁻¹ * z.2) ⁻¹' (K : Set G) := by
    ext z
    exact QuotientGroup.eq
  rw [he]
  exact hc.isClosed.preimage (continuous_fst.inv.mul continuous_snd)

section Group

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  (K : Subgroup G) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (G ⧸ K)]

/-- A pointwise smooth lift lets us descend any right-invariant smooth map. -/
private lemma descend_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    (hs : SmoothQuotientSections E K W) (f : G ⧸ K → M)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (f ∘ (QuotientGroup.mk : G → G ⧸ K))) :
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ f := by
  intro q
  obtain ⟨s,hd,he⟩ := hs q
  apply ((hf (s q)).comp q hd).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact congrArg f hy.symm

/-- Obtain one lift smooth on a neighborhood by using a transversal
for the compact subgroup. This upgrades pointwise smooth sections without
assuming that smoothness at a point extends to a neighborhood. -/
private lemma smooth_sheets [FiniteDimensional ℝ E] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [LieGroup 𝓘(ℝ,E) ∞ G] [CompactSpace K]
    (hs : SmoothQuotientSections E K W) (q : G ⧸ K) :
    ∃ s : G ⧸ K → G, ∀ᶠ y in 𝓝 q, (QuotientGroup.mk (s y) : G ⧸ K) = y ∧
      ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ s y := by
  obtain ⟨U,V,⟨B⟩⟩ := CosetDescent.exists_cosetBox (E := E) K
  let a := Quotient.out q * (B.chart (B.w₀,B.v₀))⁻¹
  let read : G ⧸ K → U :=
    CosetDescent.factor K (fun b => B.coord (a⁻¹ * b)) (by
      intro b k
      change B.coord (a⁻¹ * (b * (k : G))) = B.coord (a⁻¹ * b)
      rw [← mul_assoc,B.invariant _ k])
  have hr : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,U) ∞ read :=
    descend_smooth E K W hs read
      (B.smooth_coord.comp (show ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
        (fun b : G => a⁻¹ * b) from contMDiff_const.mul contMDiff_id))
  let p := (QuotientGroup.mk : G → G ⧸ K)
  have hp : IsOpenQuotientMap p := QuotientGroup.isOpenQuotientMap_mk
  have hn : p '' ((fun b : G => a⁻¹ * b) ⁻¹' B.patch) ∈ 𝓝 q := by
    refine (hp.isOpenMap _ (B.open_patch.preimage
      (continuous_const.mul continuous_id))).mem_nhds ?_
    refine ⟨Quotient.out q,?_,Quotient.out_eq q⟩
    change a⁻¹ * Quotient.out q ∈ B.patch
    unfold a
    rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
    exact B.in_patch B.hw₀ B.hv₀
  refine ⟨fun z => a * B.chart (read z,B.v₀),?_⟩
  filter_upwards [hn] with z hz
  obtain ⟨b,hb,rfl⟩ := hz
  have hb' : a⁻¹ * b ∈ B.patch := hb
  constructor
  · have he := B.representative hb'
    change (QuotientGroup.mk (a * B.chart (B.coord (a⁻¹ * b),B.v₀)) : G ⧸ K) =
      QuotientGroup.mk b
    rw [QuotientGroup.eq] at he ⊢
    rw [mul_inv_rev,mul_assoc]
    exact he
  · have hj : ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,U × V) ∞ (fun w : U => (w,B.v₀)) (read (p b)) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const)
    have hm : read (p b) ∈ B.base := B.coord_mem hb'
    exact contMDiffAt_const.mul ((B.smooth _ ⟨hm,B.hv₀⟩).comp _ (hj.comp _ (hr _)))

private lemma quotient_reflection (σ : G →* G)
    (hσ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ σ) (hin : Function.Involutive σ)
    (hk : ∀ k ∈ K, σ k = k)
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K))
    (hs : SmoothQuotientSections E K W) :
    ∃ r : G ⧸ K → G ⧸ K, (∀ b : G, r (QuotientGroup.mk b) = QuotientGroup.mk (σ b)) ∧
      ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ r ∧ Function.Involutive r := by
  let p := (QuotientGroup.mk : G → G ⧸ K)
  let r := CosetDescent.factor K (p ∘ σ) (by
    intro g k
    change p (σ (g * (k : G))) = p (σ g)
    rw [map_mul,hk k k.property]
    exact (QuotientGroup.eq.mpr (show (σ g)⁻¹ * (σ g * (k : G)) ∈ K by
      rw [inv_mul_cancel_left]; exact k.property)).symm)
  refine ⟨r,fun _ => rfl,descend_smooth E K W hs r (hπ.comp hσ),?_⟩
  intro q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  exact congrArg p (hin g)

private lemma quotient_countable [IsTopologicalGroup G] [SecondCountableTopology G] :
    SecondCountableTopology (G ⧸ K) := by infer_instance

end Group

section Isometry

variable {W P : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace P] [ChartedSpace W P]
  {h : P → Bil W}

private lemma mapped_comp {f g : P → P}
    (hf : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ f) (hg : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ g)
    (q : P) (v : W) :
    mappedVector (g ∘ f) q v = mappedVector g (f q) (mappedVector f q v) :=
  DFunLike.congr_fun (chartDifferential_comp W W W f g q (hf _) (hg _)) v

private lemma isometry_comp {f g : P → P} (hf : smoothMetricIsometry h f)
    (hg : smoothMetricIsometry h g) : smoothMetricIsometry h (g ∘ f) := by
  refine ⟨hg.1.comp hf.1,hg.2.1.comp hf.2.1,?_⟩
  intro x v w
  rw [mapped_comp hf.2.1 hg.2.1,mapped_comp hf.2.1 hg.2.1,
    Function.comp_apply,hg.2.2,hf.2.2]

private lemma isometry_conjugate {f g r : P → P}
    (hf : smoothMetricIsometry h f) (hg : smoothMetricIsometry h g)
    (hr : smoothMetricIsometry h r) (hi : Function.Involutive r)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    {o : P} (ho : r o = o) (hd : ∀ v : W, mappedVector r o v = -v) :
    ∃ s : P → P, Function.Involutive s ∧ s (f o) = f o ∧
      smoothMetricIsometry h s ∧ ∀ v : W, mappedVector s (f o) v = -v := by
  refine ⟨f ∘ (r ∘ g),?_,?_,isometry_comp (isometry_comp hg hr) hf,?_⟩
  · intro x
    simp only [Function.comp_apply,hgf,hi (g x),hfg]
  · simp only [Function.comp_apply,hgf,ho]
  · intro v
    rw [mapped_comp (hr.2.1.comp hg.2.1) hf.2.1,mapped_comp hg.2.1 hr.2.1,
      Function.comp_apply,hgf,hd,ho]
    have he : mappedVector f o (mappedVector g (f o) v) = v := by
      have h' := mapped_comp hg.2.1 hf.2.1 (f o) v
      rw [show f ∘ g = id from funext hfg,hgf] at h'
      exact h'.symm.trans (DFunLike.congr_fun (chartDifferential_id W (f o)) v)
    unfold mappedVector at he ⊢
    rw [map_neg,he]

end Isometry

section Symmetry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G] (K : Subgroup G)
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (G ⧸ K)]
  (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K))
  (hs : SmoothQuotientSections E K W)
  (h : (G ⧸ K) → Bil W)
  (hinv : ∀ (b : G) (q : G ⧸ K) (v w : W),
    h (b • q) (chartDifferential W W (fun p : G ⧸ K => b • p) q v)
      (chartDifferential W W (fun p : G ⧸ K => b • p) q w) = h q v w)

include hπ hs hinv in
private lemma left_iso (g : G) :
    smoothMetricIsometry h (fun q : G ⧸ K => g • q) := by
  have hl : Function.LeftInverse (fun q : G ⧸ K => g⁻¹ • q) (fun q => g • q) :=
    fun q => inv_smul_smul _ _
  have hr : Function.RightInverse (fun q : G ⧸ K => g⁻¹ • q) (fun q => g • q) :=
    fun q => smul_inv_smul _ _
  exact ⟨⟨hl.injective,hr.surjective⟩,quotientLeft_smooth E K W hπ hs g,hinv g⟩

include hπ hs in
private lemma minus_at_base (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ChartedSpace X K] (hJ : Function.Surjective (quotientFrame X E K W 1))
    (σ : G →* G) (hσ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ σ)
    (hneg : ∀ x : X, differential E E σ (Complex.I • differential X E K.subtype x) =
      -(Complex.I • differential X E K.subtype x))
    (r : G ⧸ K → G ⧸ K) (he : ∀ b : G, r (QuotientGroup.mk b) = QuotientGroup.mk (σ b))
    (hr : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ r) (v : W) :
    mappedVector r (QuotientGroup.mk (1:G)) v = -v := by
  let p := (QuotientGroup.mk : G → G ⧸ K)
  have hchain := (chartDifferential_comp E W W p r 1 (hπ 1) (hr _)).symm.trans
    ((congrArg (fun F => chartDifferential E W F (1:G))
      (show r ∘ p = p ∘ σ from funext he)).trans
      (chartDifferential_comp E E W σ p 1 (hσ _) (hπ _)))
  have hd : chartDifferential E E σ (1 : G) = differential E E σ := by
    unfold chartDifferential
    rw [map_one]
    rfl
  rw [map_one,hd] at hchain
  rw [quotientFrame_eq_translatedFrame X E K W hπ hs] at hJ
  obtain ⟨x,hx⟩ := hJ v
  unfold translatedFrame at hx
  rw [show (fun q : G ⧸ K => (1:G) • q) = id from funext fun _ => one_smul _ _,
    chartDifferential_id] at hx
  let u := Complex.I • differential X E K.subtype x
  change chartDifferential E W p 1 u = v at hx
  rw [← hx]
  have hh := DFunLike.congr_fun hchain u
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    show differential E E σ u = -u from hneg x,map_neg] at hh
  exact hh

include hπ hs hinv in
private lemma reflection_isometry (σ : G →* G) (r : G ⧸ K → G ⧸ K)
    (he : ∀ b : G, r (QuotientGroup.mk b) = QuotientGroup.mk (σ b))
    (hr : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ r) (hi : Function.Involutive r)
    (hd : ∀ v : W, mappedVector r (QuotientGroup.mk (1:G)) v = -v) :
    smoothMetricIsometry h r := by
  let o := (QuotientGroup.mk (1:G) : G ⧸ K)
  let L := fun (a : G) (q : G ⧸ K) => a • q
  have hL (a : G) : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (L a) :=
    quotientLeft_smooth E K W hπ hs a
  have ho : r o = o := (he 1).trans (congrArg QuotientGroup.mk (map_one σ))
  have hrel (b : G) : r ∘ L b = L (σ b) ∘ r := by
    funext q
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    change r (QuotientGroup.mk (b*a)) = σ b • r (QuotientGroup.mk a)
    rw [he,he,map_mul]
    rfl
  refine ⟨hi.bijective,hr,?_⟩
  intro q u v
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
  have hb : L b o = (QuotientGroup.mk b : G ⧸ K) :=
    congrArg QuotientGroup.mk (mul_one b)
  rw [← hb]
  have dh (w : W) :
      mappedVector r (L b o) (mappedVector (L b) o w) = mappedVector (L (σ b)) o (-w) := by
    rw [← mapped_comp (hL _) hr,hrel,mapped_comp hr (hL _),ho,hd]
  have hu : Function.Surjective (mappedVector (L b) o) :=
    (quotientLeft_bijective E K W hπ hs b o).surjective
  obtain ⟨i,rfl⟩ := hu u
  obtain ⟨j,rfl⟩ := hu v
  have hs' : r (L b o) = L (σ b) o := (congrFun (hrel b) o).trans (congrArg (L _) ho)
  have hl (g : G) (a c : W) :
      h (L g o) (mappedVector (L g) o a) (mappedVector (L g) o c) = h o a c := hinv _ _ _ _
  rw [hs',dh,dh,hl,hl,map_neg,map_neg,neg_apply,neg_neg]

end Symmetry

/-- The homogeneous metric and the Cartan involution provide all the
symmetric space data in the harmonic metric definition. -/
theorem symmetricQuotientGeometry_of_involution (G : ComplexManifold)
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [Group G.carrier]
    [IsTopologicalGroup G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [LieGroup 𝓘(ℝ,G.model) ∞ G.carrier]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (K : Subgroup G.carrier) [CompactSpace K] [ChartedSpace X K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G.carrier ⧸ K)] [IsManifold 𝓘(ℝ,W) ∞ (G.carrier ⧸ K)]
    (hπ : ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G.carrier → G.carrier ⧸ K))
    (hs : SmoothQuotientSections G.model K W)
    (h : (G.carrier ⧸ K) → Bil W)
    (hinv : ∀ (b : G.carrier) (q : G.carrier ⧸ K) (v w : W),
      h (b • q) (chartDifferential W W (fun p : G.carrier ⧸ K => b • p) q v)
        (chartDifferential W W (fun p : G.carrier ⧸ K => b • p) q w) = h q v w)
    (hm : IsSmoothRiemannianMetric W h)
    (σ : G.carrier →* G.carrier)
    (hσ : ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ σ)
    (hin : Function.Involutive σ) (hk : ∀ k ∈ K, σ k = k)
    (hneg : ∀ x : X, differential G.model G.model σ
      (Complex.I • differential X G.model K.subtype x) =
      -(Complex.I • differential X G.model K.subtype x)) :
    symmetricQuotientGeometry G (fun g => QuotientGroup.mk g) h := by
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  refine ⟨quotientT2 K,quotient_countable K,inferInstance,hπ,
    smooth_sheets G.model K W hs,hm.1,hm.2.1,?_,?_,?_⟩
  · intro x z hz u v
    let e := chartAt W x
    have ht := metricInChart_smooth hm x (e.symm z) (e.map_target hz)
    rw [e.right_inv hz] at ht
    have hp := (ht.clm_apply (contDiffAt_const (c := u))).clm_apply (contDiffAt_const (c := v))
    apply hp.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact chartPairing_eq_metricInChart h x hy u v
  · intro a
    exact ⟨fun p => a • p,fun _ => rfl,left_iso G.model K W hπ hs h hinv a⟩
  · intro q
    obtain ⟨r,he,hr,hrr⟩ := quotient_reflection G.model K W σ hσ hin hk hπ hs
    have hj := (quotientFrame_bijective X G.model K W hi hsplit hπ hs 1).surjective
    have hd := minus_at_base G.model K W hπ hs X hj σ hσ hneg r he hr
    have hiso := reflection_isometry G.model K W hπ hs h hinv σ r he hr hrr hd
    let o := (QuotientGroup.mk (1:G.carrier) : G.carrier ⧸ K)
    have ho : r o = o := (he 1).trans (congrArg QuotientGroup.mk (map_one σ))
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    have ha : a • o = (QuotientGroup.mk a : G.carrier ⧸ K) :=
      congrArg QuotientGroup.mk (mul_one a)
    rw [← ha]
    exact isometry_conjugate (left_iso G.model K W hπ hs h hinv a)
      (left_iso G.model K W hπ hs h hinv a⁻¹) hiso hrr
      (smul_inv_smul a) (inv_smul_smul a) ho hd

end NzLean.NonlinearHarmonicMetrics.Definition515
end
