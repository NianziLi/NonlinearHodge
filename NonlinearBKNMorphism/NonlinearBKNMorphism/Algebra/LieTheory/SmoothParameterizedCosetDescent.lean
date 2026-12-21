import NonlinearBKNMorphism.Algebra.LieTheory.CompactSubgroupAtlas

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Algebra.LieGroups

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv 2602.13838v3, §5, proof of Proposition 5.28,
   near line 2219. The Cartan coordinates and their inverse descend
   through right cosets. The auxiliary parameter is retained throughout.
   The construction uses the actual quotient topology and supplies a
   smooth atlas and smooth local sections of the coset projection.

   We work with the underlying real Lie group. Connectedness, complex
   reductivity and maximality of the compact subgroup are unnecessary
   for this step. -/

namespace CosetDescent

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [Group H]

/-- The value on a coset is independent of the chosen representative. -/
def factor {A : Type*} (K : Subgroup H) (f : H → A) (hf : RightInvariant K f) :
    H ⧸ K → A :=
  Quotient.lift f fun a b hab => by
    have h : a⁻¹ * b ∈ K := QuotientGroup.eq.mp
      (show (QuotientGroup.mk a : H ⧸ K) = QuotientGroup.mk b from Quotient.sound hab)
    have he := hf a ⟨a⁻¹ * b,h⟩
    change f (a * (a⁻¹ * b)) = f a at he
    rw [mul_inv_cancel_left] at he
    exact he.symm

variable [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace E H]
  [IsManifold 𝓘(ℝ,E) ∞ H] [LieGroup 𝓘(ℝ,E) ∞ H]

namespace CosetBox

variable {K : Subgroup H} {W V : Submodule ℝ E} (B : CosetBox K W V)

private def readCoord (g : H) : H ⧸ K → W :=
  factor K (fun h => B.coord (g⁻¹ * h)) (by
    intro h k
    change B.coord (g⁻¹ * (h * (k : H))) = B.coord (g⁻¹ * h)
    rw [← mul_assoc,B.invariant _ k])

private def liftCoord (g : H) (w : W) := g * B.chart (w,B.v₀)

private theorem smooth_read (g : H) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (fun h : H => B.coord (g⁻¹ * h)) :=
  B.smooth_coord.comp (contMDiff_const.mul contMDiff_id)

private theorem smooth_lift (g : H) :
    ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ (B.liftCoord g) B.base := by
  intro w hw
  have hi : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W × V) ∞ (fun z : W => (z,B.v₀)) w :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const)
  have hm : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ (B.liftCoord g) w :=
    contMDiffAt_const.mul ((B.smooth _ ⟨hw,B.hv₀⟩).comp w hi)
  exact hm.contMDiffWithinAt

/-- A translated transversal gives a chart on the topological quotient. -/
private def cosetChart (g : H) : OpenPartialHomeomorph (H ⧸ K) W := by
  let q : H → H ⧸ K := QuotientGroup.mk
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have hc : Continuous (B.readCoord g) := by
    apply hq.isQuotientMap.continuous_iff.mpr
    exact (B.smooth_read g).continuous
  exact {
    toFun := B.readCoord g
    invFun := fun w => q (B.liftCoord g w)
    source := q '' ((fun h : H => g⁻¹ * h) ⁻¹' B.patch)
    target := B.base
    map_source' := by
      rintro _ ⟨h,hh,rfl⟩
      exact B.coord_mem (show g⁻¹ * h ∈ B.patch from hh)
    map_target' := by
      intro w hw
      refine ⟨B.liftCoord g w,?_,rfl⟩
      change g⁻¹ * (g * B.chart (w,B.v₀)) ∈ B.patch
      rw [inv_mul_cancel_left]
      exact B.in_patch hw B.hv₀
    left_inv' := by
      rintro _ ⟨h,hh,rfl⟩
      have hr := B.representative (show g⁻¹ * h ∈ B.patch from hh)
      change (QuotientGroup.mk (g * B.chart (B.coord (g⁻¹ * h),B.v₀)) : H ⧸ K) =
        QuotientGroup.mk h
      rw [QuotientGroup.eq] at hr ⊢
      rw [mul_inv_rev,mul_assoc]
      exact hr
    right_inv' := by
      intro w hw
      change B.coord (g⁻¹ * (g * B.chart (w,B.v₀))) = w
      rw [inv_mul_cancel_left]
      exact B.coord_eq _ ⟨hw,B.hv₀⟩
    open_source := hq.isOpenMap _
      (B.open_patch.preimage (continuous_const.mul continuous_id))
    open_target := B.open_base
    continuousOn_toFun := hc.continuousOn
    continuousOn_invFun := hq.continuous.comp_continuousOn (B.smooth_lift g).continuousOn }

private def shift (q : H ⧸ K) : H :=
  Quotient.out q * (B.chart (B.w₀,B.v₀))⁻¹

/-- The quotient atlas is independent of the map being descended. -/
def quotientCharts : ChartedSpace W (H ⧸ K) where
  atlas := Set.range B.cosetChart
  chartAt q := B.cosetChart (B.shift q)
  mem_chart_source q := by
    refine ⟨Quotient.out q,?_,Quotient.out_eq q⟩
    change (B.shift q)⁻¹ * Quotient.out q ∈ B.patch
    rw [shift,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
    exact B.in_patch B.hw₀ B.hv₀
  chart_mem_atlas q := ⟨B.shift q,rfl⟩

theorem quotient_manifold :
    letI := B.quotientCharts
    IsManifold 𝓘(ℝ,W) ∞ (H ⧸ K) := by
  letI := B.quotientCharts
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i,rfl⟩ := (show e ∈ Set.range B.cosetChart from he)
  obtain ⟨j,rfl⟩ := (show e' ∈ Set.range B.cosetChart from he')
  intro w hw
  have hs := (B.smooth_read j (B.liftCoord i w)).comp w
    ((B.smooth_lift i).contMDiffAt (B.open_base.mem_nhds hw.1.1))
  exact (contMDiffAt_iff_contDiffAt.mp hs).contDiffWithinAt

/-- The ordinary coset projection is smooth for the constructed atlas. -/
theorem smooth_projection :
    letI := B.quotientCharts
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : H → H ⧸ K) := by
  letI := B.quotientCharts
  letI : IsManifold 𝓘(ℝ,W) ∞ (H ⧸ K) := B.quotient_manifold
  let π : H → H ⧸ K := QuotientGroup.mk
  have hq : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
  intro h
  let q := π h
  let e := chartAt W q
  have hmem : q ∈ e.source := mem_chart_source W q
  have hi : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (fun z => e (π z)) h :=
    B.smooth_read (B.shift q) h
  have hs := (hi.contMDiffAt (e.open_target.mem_nhds (e.map_source hmem))).comp h he
  apply hs.congr_of_eventuallyEq
  filter_upwards [(hq.continuous.tendsto h).eventually
    (e.open_source.mem_nhds hmem)] with z hz
  exact (e.left_inv hz).symm

/-- Every coset has a smooth local right inverse of the projection. -/
theorem local_section :
    letI := B.quotientCharts
    ∀ q : H ⧸ K, ∃ s : H ⧸ K → H,
      ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ s q ∧
      ∀ᶠ z in 𝓝 q, (QuotientGroup.mk (s z) : H ⧸ K) = z := by
  letI := B.quotientCharts
  letI : IsManifold 𝓘(ℝ,W) ∞ (H ⧸ K) := B.quotient_manifold
  intro q
  let g := B.shift q
  let e := chartAt W q
  have hmem : q ∈ e.source := mem_chart_source W q
  have he : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ e e.source :=
    contMDiffOn_chart
  refine ⟨fun z => B.liftCoord g (e z),?_,?_⟩
  · exact ((B.smooth_lift g).contMDiffAt (B.open_base.mem_nhds (e.map_source hmem))).comp q
      (he.contMDiffAt (e.open_source.mem_nhds hmem))
  · filter_upwards [e.open_source.mem_nhds hmem] with z hz
    exact e.left_inv hz

end CosetBox

variable {EP HP P EN HN N : Type*}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [TopologicalSpace N] [ChartedSpace HN N]
  (IP : ModelWithCorners ℝ EP HP) (IN : ModelWithCorners ℝ EN HN)
  [IsManifold IP ∞ P] [IsManifold IN ∞ N]

/-- Smooth parameterized descent for a compact subgroup of any
finite-dimensional real Lie group. The quotient structure is chosen
before quantifying over smooth invariant functions. -/
theorem forCompactSubgroup [T2Space H] [SecondCountableTopology H]
    (K : Subgroup H) (hK : IsCompact (K : Set H)) :
    ∃ (W : Submodule ℝ E) (c : ChartedSpace W (H ⧸ K)),
      letI := c
      IsManifold 𝓘(ℝ,W) ∞ (H ⧸ K) ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : H → H ⧸ K) ∧
      ∀ f : P × H → N, ContMDiff (IP.prod 𝓘(ℝ,E)) IN ∞ f →
        (∀ (p : P) (h : H) (k : K), f (p,h * (k : H)) = f (p,h)) →
        ∃! g : P × (H ⧸ K) → N, ContMDiff (IP.prod 𝓘(ℝ,W)) IN ∞ g ∧
          ∀ (p : P) (h : H), g (p,QuotientGroup.mk h) = f (p,h) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨W,V,⟨B⟩⟩ := exists_cosetBox (E := E) K
  letI := B.quotientCharts
  letI : IsManifold 𝓘(ℝ,W) ∞ (H ⧸ K) := B.quotient_manifold
  refine ⟨W,B.quotientCharts,B.quotient_manifold,B.smooth_projection,?_⟩
  intro f hf hinv
  let g := fun z : P × (H ⧸ K) =>
    factor K (fun h => f (z.1,h)) (fun h k => hinv z.1 h k) z.2
  have hg (p : P) (h : H) : g (p,QuotientGroup.mk h) = f (p,h) := rfl
  refine ⟨g,⟨?_,hg⟩,?_⟩
  · intro z
    obtain ⟨s,hs,hsec⟩ := B.local_section z.2
    have h₁ : ContMDiffAt (IP.prod 𝓘(ℝ,W)) IP ∞
        (fun y : P × (H ⧸ K) => y.1) z := contMDiff_fst z
    have h₂ : ContMDiffAt (IP.prod 𝓘(ℝ,W)) 𝓘(ℝ,W) ∞
        (fun y : P × (H ⧸ K) => y.2) z := contMDiff_snd z
    have hlocal : ContMDiffAt (IP.prod 𝓘(ℝ,W)) IN ∞
        (fun y => f (y.1,s y.2)) z :=
      (hf (z.1,s z.2)).comp z (h₁.prodMk (hs.comp z h₂))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto z).eventually hsec] with y hy
    exact (congrArg (fun q => g (y.1,q)) hy).symm.trans (hg y.1 (s y.2))
  · intro g' hg'
    funext z
    rcases z with ⟨p,q⟩
    induction q using Quotient.inductionOn with
    | _ h => exact (hg'.2 p h).trans (hg p h).symm

end CosetDescent

open CosetDescent

/-- For a compact subgroup L of a finite-dimensional real Lie group G
and a relatively closed subgroup K of L, invariant smooth maps descend
uniquely for both H = G and H = L. In the first quotient the subgroup is
transported along the inclusion of L into G. The two quotient atlases and
the smooth structure on L are constructed from the given hypotheses. -/
theorem smoothParameterizedCosetDescent
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G]
    {EP HP P EN HN N : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    [TopologicalSpace P] [ChartedSpace HP P]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    [TopologicalSpace N] [ChartedSpace HN N]
    (IP : ModelWithCorners ℝ EP HP) (IN : ModelWithCorners ℝ EN HN)
    [IsManifold IP ∞ P] [IsManifold IN ∞ N]
    (L : Subgroup G) (hL : IsCompact (L : Set G))
    (K : Subgroup L) (hK : IsClosed (K : Set L)) :
    (∃ (W : Submodule ℝ E) (c : ChartedSpace W (G ⧸ K.map L.subtype)),
      letI := c
      IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K.map L.subtype) ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K.map L.subtype) ∧
      ∀ f : P × G → N, ContMDiff (IP.prod 𝓘(ℝ,E)) IN ∞ f →
        (∀ (p : P) (h : G) (k : K.map L.subtype), f (p,h * (k : G)) = f (p,h)) →
        ∃! g : P × (G ⧸ K.map L.subtype) → N,
          ContMDiff (IP.prod 𝓘(ℝ,W)) IN ∞ g ∧
          ∀ (p : P) (h : G), g (p,QuotientGroup.mk h) = f (p,h)) ∧
    (∃ (V : Submodule ℝ E) (a : ChartedSpace V L),
      letI := a
      IsManifold 𝓘(ℝ,V) ∞ L ∧ LieGroup 𝓘(ℝ,V) ∞ L ∧
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (Subtype.val : L → G) ∧
      ∃ (W : Submodule ℝ V) (c : ChartedSpace W (L ⧸ K)),
        letI := c
        IsManifold 𝓘(ℝ,W) ∞ (L ⧸ K) ∧
        ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : L → L ⧸ K) ∧
        ∀ f : P × L → N, ContMDiff (IP.prod 𝓘(ℝ,V)) IN ∞ f →
          (∀ (p : P) (h : L) (k : K), f (p,h * (k : L)) = f (p,h)) →
          ∃! g : P × (L ⧸ K) → N, ContMDiff (IP.prod 𝓘(ℝ,W)) IN ∞ g ∧
            ∀ (p : P) (h : L), g (p,QuotientGroup.mk h) = f (p,h)) := by
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  letI : SecondCountableTopology L :=
    (show Topology.IsInducing (Subtype.val : L → G) from ⟨rfl⟩).secondCountableTopology
  have hk : IsCompact (K : Set L) := hK.isCompact
  have hkG : IsCompact ((K.map L.subtype : Subgroup G) : Set G) :=
    hk.image (continuous_subtype_val : Continuous (Subtype.val : L → G))
  constructor
  · exact forCompactSubgroup (E := E) (P := P) (N := N) IP IN (K.map L.subtype) hkG
  · obtain ⟨U,V,⟨B⟩⟩ := exists_cosetBox (E := E) L
    letI := B.subgroupCharts
    letI : IsManifold 𝓘(ℝ,V) ∞ L := B.subgroup_manifold
    letI : LieGroup 𝓘(ℝ,V) ∞ L := B.subgroup_lieGroup
    exact ⟨V,B.subgroupCharts,B.subgroup_manifold,B.subgroup_lieGroup,B.smooth_subtype,
      forCompactSubgroup (E := V) (P := P) (N := N) IP IN K hk⟩

end ComplexFiberBundle.Algebra.LieGroups

end