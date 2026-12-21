import NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesReduction
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactRealFormMetricDescent
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
noncomputable section
open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open NzLean.Algebra.RealFormDifferentialExtension (differential coordMap unitCoord)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank (rightTangent compactLie)
namespace ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]

omit [FiniteDimensional ℂ E] [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G] in
lemma coordExp_tangent (c : ExpChart G E)
    (tan : ∀ X, chartD E E c.exp 0 X = X) (hol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp) :
    HasFDerivAt (chartAt E (1:G) ∘ c.exp) (ContinuousLinearMap.id ℝ E) 0 := by
  have hd := (hol 0).hasMFDerivAt.2
  rw [show Set.range 𝓘(ℂ,E) = Set.univ from Set.eq_univ_of_forall (fun t => ⟨t,rfl⟩),
    hasFDerivWithinAt_univ] at hd
  have he : HasFDerivAt (chartAt E (c.exp 0) ∘ c.exp) (chartD E E c.exp 0) 0 := hd
  have hid : chartD E E c.exp 0 = ContinuousLinearMap.id ℂ E := ContinuousLinearMap.ext (tan)
  rw [c.exp_zero,hid] at he
  exact he.restrictScalars ℝ

omit [FiniteDimensional ℂ E] [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G] in
lemma coordLog_tangent (c : ExpChart G E)
    (tan : ∀ X, chartD E E c.exp 0 X = X) (hol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp) :
    HasFDerivAt (c.exp.symm ∘ (chartAt E (1:G)).symm) (ContinuousLinearMap.id ℝ E)
      (unitCoord E G) := by
  let i := chartAt E (1:G)
  let b := i 1
  let F := c.exp.symm ∘ i.symm
  have hs : 1 ∈ i.source := mem_chart_source E _
  have ht : b ∈ i.target := i.map_source hs
  have hm : i.symm b = 1 := i.left_inv hs
  have he : i.symm b ∈ c.exp.target := by
    rw [hm,← c.exp_zero]; exact c.exp.map_source c.zero_mem
  have hF : ContinuousAt F b := (c.exp.continuousAt_symm he).comp (i.continuousAt_symm ht)
  have hz : F b = 0 := by
    unfold F
    rw [Function.comp_apply,hm,← c.exp_zero,c.exp.left_inv c.zero_mem]
  have hd : HasFDerivAt (i ∘ c.exp) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) (F b) := by
    rw [hz]
    exact coordExp_tangent c tan hol
  apply HasFDerivAt.of_local_left_inverse hF hd
  filter_upwards [i.open_target.mem_nhds ht,
    (i.continuousAt_symm ht).eventually (c.exp.open_target.eventually_mem he)] with x hx hy
  change i (c.exp (c.exp.symm (i.symm x))) = x
  rw [c.exp.right_inv hy,i.right_inv hx]

/-- The inclusion differential of an embedded compact real form
lands in the real-time Lie algebra of the compact subgroup. -/
theorem inclusion_mem (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hG : IsComplexReductive E G) (L : Subgroup G) (hc : IsCompact (L : Set G))
    [ChartedSpace X L] (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype) (v : X) :
    differential X E L.subtype v ∈ subgroupLie E G L := by
  obtain ⟨c,graph,tan,hol⟩ := cartanExpChart hG
  rw [← cartanCompactLieCoe hG c graph L hc]
  apply (rightTangent c L hc 1 _).mpr
  let a := chartAt X (1:L)
  let i := chartAt E (1:G)
  let b := unitCoord X L
  let l : ℝ → X := fun t => b + t • v
  let u := coordMap X E L.subtype
  let γ : ℝ → G := fun t => (a.symm (l t) : G)
  have h0 : l 0 = b := by simp [l]
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add b)
  have ha : (1:L) ∈ a.source := mem_chart_source X _
  have hγ : γ 0 = 1 := by
    unfold γ
    rw [h0,show a.symm b = 1 from a.left_inv ha]; rfl
  have hγc : ContinuousAt γ 0 := by
    have ht : l 0 ∈ a.target := h0.symm ▸ a.map_source ha
    exact continuous_subtype_val.continuousAt.comp
      ((a.continuousAt_symm ht).comp hl.continuousAt)
  refine ⟨γ,hγ,fun t => (a.symm (l t)).property,hγc,?_⟩
  have hu : ContDiffAt ℝ ∞ u b := by
    have hh := (contMDiffAt_iff.mp (hi 1)).2
    rw [show Set.range 𝓘(ℝ,X) = Set.univ from Set.eq_univ_of_forall (fun t => ⟨t,rfl⟩),
      contDiffWithinAt_univ] at hh
    exact hh
  have hd : HasFDerivAt u (differential X E L.subtype) (l 0) := by
    rw [h0]
    exact (hu.differentiableAt (by simp)).hasFDerivAt
  have hi' : HasFDerivAt (c.exp.symm ∘ i.symm) (ContinuousLinearMap.id ℝ E) (u (l 0)) := by
    change HasFDerivAt _ _ (i (γ 0))
    rw [hγ]
    exact coordLog_tangent c tan hol
  apply (hi'.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hl)).congr_of_eventuallyEq
  have hm : γ 0 ∈ i.source := by rw [hγ]; exact mem_chart_source E _
  filter_upwards [hγc.eventually (i.open_source.eventually_mem hm)] with t ht
  change c.exp.symm (γ t * (1:G)⁻¹) = c.exp.symm (i.symm (i (γ t)))
  rw [i.left_inv ht,inv_one,mul_one]

theorem compactSpans_of_realForm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hG : IsComplexReductive E G) (L : Subgroup G) (hc : IsCompact (L : Set G))
    [ChartedSpace X L] (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E L.subtype z.1 + Complex.I • differential X E L.subtype z.2)) :
    CompactSpans E L := by
  intro Z
  obtain ⟨⟨u,v⟩,hz⟩ := hsplit.surjective Z
  exact ⟨_,inclusion_mem X hG L hc hi v,_,inclusion_mem X hG L hc hi u,(add_comm _ _).trans hz⟩

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G] in
/-- The quotient by L itself has no residual factor L / L. -/
lemma simplyConnected_of_cartan (L : Subgroup G)
    (h : HasCartanCosetDiffeomorphism E L ⊤) : SimplyConnectedSpace (G ⧸ L) := by
  obtain ⟨D,V,W,U,a,b,c,_,_,_,_,_,_,_,_,_,_,f,hf,_,j,hj,hL,hR⟩ := h
  let := a
  let := b
  let := c
  have : Subsingleton (L ⧸ (⊤ : Subgroup L)) := QuotientGroup.subsingleton_iff.mpr rfl
  let e : (G ⧸ (⊤ : Subgroup L).map L.subtype) ≃ₜ D :=
    { toFun := fun q => (j q).1
      invFun := fun z => f (z,QuotientGroup.mk 1)
      left_inv := fun q => by
        dsimp only
        rw [show ((j q).1,(QuotientGroup.mk 1 : L ⧸ (⊤ : Subgroup L))) = j q from
          Prod.ext rfl (Subsingleton.elim _ _)]
        exact hR q
      right_inv := fun z => congrArg Prod.fst (hL (z,QuotientGroup.mk 1))
      continuous_toFun := hj.continuous.fst
      continuous_invFun := hf.continuous.comp (continuous_id.prodMk continuous_const) }
  have hs := e.toHomotopyEquiv.simplyConnectedSpace
  have eq : (⊤ : Subgroup L).map L.subtype = L := by
    ext y
    exact ⟨fun ⟨z,_,hz⟩ => hz ▸ z.property,fun hy => ⟨⟨y,hy⟩,trivial,rfl⟩⟩
  rw [eq] at hs
  exact hs

/-- Hausdorff smooth quotient with the actual projection and local sections. -/
theorem realFormQuotientCharts (hG : IsComplexReductive E G) (L : Subgroup G)
    (hc : IsCompact (L : Set G)) :
    ∃ (W : Submodule ℝ E) (a : ChartedSpace W (G ⧸ L)),
      letI := a
      IsManifold 𝓘(ℝ,W) ∞ (G ⧸ L) ∧
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ L) ∧
        SmoothQuotientSections E L W := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : LieGroup 𝓘(ℝ,E) ∞ G := cartanRealLieGroup hG
  let : CompactSpace L := isCompact_iff_compactSpace.mp hc
  obtain ⟨W,V,⟨A⟩⟩ := CosetDescent.exists_cosetBox (E := E) L
  exact ⟨W,A.quotientCharts,A.quotient_manifold,A.smooth_projection,A.local_section⟩

theorem canonicalLine (hG : IsComplexReductive E G) (Y : E) :
    ∃ f : ℝ → G, f 0 = 1 ∧ (∀ s t : ℝ, f (s+t) = f s * f t) ∧
      Tendsto f (𝓝 0) (𝓝 1) ∧ HasDerivAt (fun t => chartAt E (1:G) (f t)) Y 0 ∧
      ExpGraph E G Y (f 1) := by
  obtain ⟨c,graph,tan,hol⟩ := cartanExpChart hG
  let l : ℝ → E := fun t => t • Y
  let f := c.exp ∘ l
  have hl : HasDerivAt l Y 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const Y
  have hz : l 0 = 0 := zero_smul _ _
  have hf : f 0 = 1 := by unfold f; rw [Function.comp_apply,hz,c.exp_zero]
  have hd : HasFDerivAt (chartAt E (1:G) ∘ c.exp) (ContinuousLinearMap.id ℝ E) (l 0) := by
    rw [hz]
    exact coordExp_tangent c tan hol
  refine ⟨f,hf,c.exp_add Y,?_,hd.comp_hasDerivAt 0 hl,?_⟩
  · rw [← hf]
    exact (hol.continuous.continuousAt.comp hl.continuousAt).tendsto
  · apply (graph _ _).mpr
    simp [f,l]

end ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
end
