import NonlinearBKNMorphism.Algebra.LieTheory.CartanExponentialImmersion
import NonlinearBKNMorphism.Algebra.LieTheory.SmoothParameterizedCosetDescent
import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold
noncomputable section

open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank

namespace ComplexFiberBundle.Algebra.LieGroups

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]

set_option maxSynthPendingDepth 6
open NonlinearHodge.PaperGeometry.Submersion

private theorem realSmoothOfHolomorphic
    {F M N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,F) 1 N]
    {f : M → N} (df : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) f) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  letI : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  intro x
  let a := chartAt E x
  let b := chartAt F (f x)
  let u := a x
  have ha : x ∈ a.source := mem_chart_source E x
  have hb : f x ∈ b.source := mem_chart_source F (f x)
  have ht : Tendsto a.symm (𝓝 u) (𝓝 x) := by
    simpa only [u,a.left_inv ha] using (a.symm.continuousAt (a.map_source ha)).tendsto
  have hfb := ht.eventually ((df x).continuousAt.eventually (b.open_source.mem_nhds hb))
  have d : ∀ᶠ y in 𝓝 u, DifferentiableAt ℂ (b ∘ f ∘ a.symm) y := by
    filter_upwards [a.open_target.mem_nhds (a.map_source ha),hfb] with z hz hz'
    have da := (mdifferentiable_chart (I := 𝓘(ℂ,E)) x).mdifferentiableAt_symm hz
    have db := (mdifferentiable_chart (I := 𝓘(ℂ,F)) (f x)).mdifferentiableAt hz'
    exact mdifferentiableAt_iff_differentiableAt.mp (db.comp z ((df (a.symm z)).comp z da))
  have r := contDiffAt_of_eventually_differentiableAt d
  apply contMDiffAt_iff.mpr
  exact ⟨(df x).continuousAt, by simpa [u,a,b,mfld_simps] using r.contDiffWithinAt (s := range 𝓘(ℝ,E))⟩

theorem cartanRealLieGroup (hG : IsComplexReductive E G) : LieGroup 𝓘(ℝ,E) ∞ G := by
  have prod_reg : IsManifold ((𝓘(ℂ,E)).prod 𝓘(ℂ,E)) 1 (G × G) := inferInstance
  letI : ChartedSpace (E × E) (G × G) := prodChartedSpace E G E G
  have hm : MDifferentiable 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun p : G × G => p.1 * p.2) := by
    rw [modelWithCornersSelf_prod]; exact hG.1
  letI : IsManifold 𝓘(ℂ,E × E) 1 (G × G) := by
    rw [modelWithCornersSelf_prod]; exact prod_reg
  letI : IsManifold 𝓘(ℝ,E) ∞ G := underlyingRealManifold
  refine { contMDiff_mul := ?_, contMDiff_inv := realSmoothOfHolomorphic hG.2.1 }
  rw [← modelWithCornersSelf_prod]
  exact realSmoothOfHolomorphic hm

variable [IsTopologicalGroup G]

open CosetDescent

/-- The actual quotient atlases and the smooth forward Cartan map. -/
theorem smoothCartanInjection (hG : IsComplexReductive E G)
    (L : Subgroup G) (hL : IsMaximalCompact L) (K : Subgroup L) (hK : IsClosed (K : Set L)) :
    ∃ (D : Submodule ℝ E) (V : Submodule ℝ E) (W : Submodule ℝ V) (U : Submodule ℝ E)
      (a : ChartedSpace V L) (b : ChartedSpace W (L ⧸ K))
      (c : ChartedSpace U (G ⧸ K.map L.subtype)),
      letI := a
      letI := b
      letI := c
      (D : Set E) = subgroupLie E G L ∧
      IsManifold 𝓘(ℝ,V) ∞ L ∧ LieGroup 𝓘(ℝ,V) ∞ L ∧
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (Subtype.val : L → G) ∧
      IsManifold 𝓘(ℝ,W) ∞ (L ⧸ K) ∧ IsManifold 𝓘(ℝ,U) ∞ (G ⧸ K.map L.subtype) ∧
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : L → L ⧸ K) ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,U) ∞ (QuotientGroup.mk : G → G ⧸ K.map L.subtype) ∧
      (∀ q : L ⧸ K, ∃ s : L ⧸ K → L,
        ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ s q ∧
        ∀ᶠ y in 𝓝 q, (QuotientGroup.mk (s y) : L ⧸ K) = y) ∧
      (∀ q : G ⧸ K.map L.subtype, ∃ s : G ⧸ K.map L.subtype → G,
        ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,E) ∞ s q ∧
        ∀ᶠ y in 𝓝 q, (QuotientGroup.mk (s y) : G ⧸ K.map L.subtype) = y) ∧
      ∃ g : D × (L ⧸ K) → G ⧸ K.map L.subtype,
        ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,U) ∞ g ∧
        Function.Injective g ∧
        (∀ (X : D) (a : L) (x : G), ExpGraph E G (Complex.I • (X : E)) x →
          g (X, QuotientGroup.mk a) = QuotientGroup.mk (x * (a : G))) ∧
        (Function.Surjective g ↔ ∀ y : G, ∃ (X : D) (x : G) (a : L),
          ExpGraph E G (Complex.I • (X : E)) x ∧ x * (a : G) = y) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : LieGroup 𝓘(ℝ,E) ∞ G := cartanRealLieGroup hG
  obtain ⟨e,graph,_,hol⟩ := cartanExpChart hG
  let D := compactLie e L hL.1
  have hD : (D : Set E) = subgroupLie E G L := cartanCompactLieCoe hG e graph L hL.1
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL.1
  letI : SecondCountableTopology L :=
    (show Topology.IsInducing (Subtype.val : L → G) from ⟨rfl⟩).secondCountableTopology
  have hk : IsCompact (K : Set L) := hK.isCompact
  have hkg : IsCompact ((K.map L.subtype : Subgroup G) : Set G) :=
    hk.image (continuous_subtype_val : Continuous (Subtype.val : L → G))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  letI : CompactSpace (K.map L.subtype) := isCompact_iff_compactSpace.mp hkg
  obtain ⟨U,T,⟨Q⟩⟩ := exists_cosetBox (E := E) (K.map L.subtype)
  let c := Q.quotientCharts
  letI := c
  letI : IsManifold 𝓘(ℝ,U) ∞ (G ⧸ K.map L.subtype) := Q.quotient_manifold
  have hπ := Q.smooth_projection
  obtain ⟨R,V,⟨A⟩⟩ := exists_cosetBox (E := E) L
  let a := A.subgroupCharts
  letI := a
  letI : IsManifold 𝓘(ℝ,V) ∞ L := A.subgroup_manifold
  letI : LieGroup 𝓘(ℝ,V) ∞ L := A.subgroup_lieGroup
  have hinc := A.smooth_subtype
  obtain ⟨W,Y,⟨B⟩⟩ := exists_cosetBox (E := V) K
  let b := B.quotientCharts
  letI := b
  letI : IsManifold 𝓘(ℝ,W) ∞ (L ⧸ K) := B.quotient_manifold
  let f : D × L → G ⧸ K.map L.subtype := fun p =>
    QuotientGroup.mk (e.exp (Complex.I • (p.1 : E)) * (p.2 : G))
  have hf : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,U) ∞ f := by
    let C : D →L[ℝ] E := Complex.I • D.subtypeL
    have hC : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ C := contMDiff_iff_contDiff.mpr C.contDiff
    have he : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp := realSmoothOfHolomorphic hol
    have h₁ : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) ∞
        (fun p : D × L => e.exp (C p.1)) := (he.comp hC).comp contMDiff_fst
    have h₂ : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) ∞
        (fun p : D × L => (p.2 : G)) := hinc.comp contMDiff_snd
    exact hπ.comp (h₁.mul h₂)
  have inv (X : D) (a : L) (k : K) : f (X,a * k.val) = f (X,a) := by
    symm
    apply QuotientGroup.eq.mpr
    change (e.exp (Complex.I • (X : E)) * (a : G))⁻¹ *
      (e.exp (Complex.I • (X : E)) * ((a : G) * (k.val : G))) ∈ K.map L.subtype
    rw [← mul_assoc _ (a : G) (k.val : G),inv_mul_cancel_left]
    exact ⟨k.val,k.property,rfl⟩
  let g := fun z : D × (L ⧸ K) =>
    factor K (fun h => f (z.1,h)) (fun h k => inv z.1 h k) z.2
  have ag (X : D) (r : L) : g (X,QuotientGroup.mk r) = f (X,r) := rfl
  have dg : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,U) ∞ g := by
    intro z
    obtain ⟨s,hs,hsec⟩ := B.local_section z.2
    have h₁ : ContMDiffAt ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,D) ∞
        (fun y : D × (L ⧸ K) => y.1) z := contMDiff_fst z
    have h₂ : ContMDiffAt ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,W) ∞
        (fun y : D × (L ⧸ K) => y.2) z := contMDiff_snd z
    have hlocal : ContMDiffAt ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,U) ∞
        (fun y => f (y.1,s y.2)) z :=
      (hf (z.1,s z.2)).comp (f := fun y : D × (L ⧸ K) => (y.1,s y.2)) z (h₁.prodMk (hs.comp z h₂))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto z).eventually hsec] with y hy
    exact (congrArg (fun q => g (y.1,q)) hy).symm.trans (ag y.1 (s y.2))
  refine ⟨D,V,W,U,a,b,c,hD,A.subgroup_manifold,A.subgroup_lieGroup,hinc,
    B.quotient_manifold,Q.quotient_manifold,B.smooth_projection,hπ,
    B.local_section,Q.local_section,g,dg,?_,?_,?_⟩
  · rintro ⟨X,u⟩ ⟨Y,v⟩ eq
    obtain ⟨a,rfl⟩ : ∃ a : L, QuotientGroup.mk a = u := Quotient.exists_rep u
    obtain ⟨b,rfl⟩ : ∃ b : L, QuotientGroup.mk b = v := Quotient.exists_rep v
    have hx : (X : E) ∈ subgroupLie E G L := by rw [← hD]; exact X.property
    have hy : (Y : E) ∈ subgroupLie E G L := by rw [← hD]; exact Y.property
    let X' : ↥(subgroupLie E G L) := ⟨X.val,hx⟩
    let Y' : ↥(subgroupLie E G L) := ⟨Y.val,hy⟩
    obtain ⟨at_mk,inj,_⟩ := cartanCosetMapProperties hG L hL K
    have eq' : cartanCosetMap L K (X', QuotientGroup.mk a) =
        cartanCosetMap L K (Y', QuotientGroup.mk b) := by
      rw [at_mk X' a _ ((graph _ _).mpr rfl), at_mk Y' b _ ((graph _ _).mpr rfl)]
      rw [ag,ag] at eq
      exact eq
    have iv := inj eq'
    have ee : X' = Y' := congrArg (fun p : ↥(subgroupLie E G L) × (L ⧸ K) => p.1) iv
    have kk := congrArg (fun p : ↥(subgroupLie E G L) × (L ⧸ K) => p.2) iv
    exact Prod.ext (Subtype.ext (congrArg (fun u : ↥(subgroupLie E G L) => u.val) ee)) kk
  · intro X a x hx
    rw [ag,← (graph _ _).mp hx]
  · constructor
    · intro hg y
      obtain ⟨⟨X,u⟩,he⟩ := hg (QuotientGroup.mk y)
      obtain ⟨a,rfl⟩ : ∃ a : L, QuotientGroup.mk a = u := Quotient.exists_rep u
      rw [ag] at he
      let x := e.exp (Complex.I • (X : E))
      have hk : (x * (a : G))⁻¹ * y ∈ K.map L.subtype := QuotientGroup.eq.mp he
      obtain ⟨k,_,hk⟩ := hk
      refine ⟨X,x,a*k,(graph _ _).mpr rfl,?_⟩
      change x * ((a : G) * (k : G)) = y
      change (k : G) = (x * (a : G))⁻¹ * y at hk
      rw [← mul_assoc,hk,mul_inv_cancel_left]
    · intro h y
      obtain ⟨z,rfl⟩ : ∃ z : G, QuotientGroup.mk z = y := Quotient.exists_rep y
      obtain ⟨X,x,a,hx,rfl⟩ := h z
      refine ⟨(X,QuotientGroup.mk a),?_⟩
      rw [ag,← (graph _ _).mp hx]

end ComplexFiberBundle.Algebra.LieGroups
end
