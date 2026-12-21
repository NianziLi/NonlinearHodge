import NonlinearBKNMorphism.Algebra.LieTheory.RealFormGerms
import NonlinearBKNMorphism.Algebra.LieTheory.LocalProductDescent
import NonlinearBKNMorphism.Algebra.LieTheory.CentralQuotientCoverKernel

/-!
Li–Sheng, arXiv:2602.13838v3, Associated bundles, Definition 2.34,
line 1051. This is the universal extension step for a finite central
quotient. The differential is extended by complex linearity and integrated
locally. Based path products implement integration on the universal cover
and descent using the hypothesis on the fundamental group.

The canonical quotient charts are the open sheets of the finite quotient
projection, followed by charts of the original Lie group. Regularity in
these charts is expressed below using the lifted maps. The subgroup D is
Z.comap L.subtype, which represents Z intersected with the identity
component by the two containment hypotheses.
-/

noncomputable section

open Set Filter Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.CentralQuotientCoverKernel

namespace ComplexFiberBundle.Algebra.LieGroups.CentralExtension

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

private theorem projection_one {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (x : G) :
    QuotientGroup.mk' N x = 1 ↔ x ∈ N := by
  change (QuotientGroup.mk x : G ⧸ N) = 1 ↔ x ∈ N
  apply QuotientGroup.eq_one_iff

/-- Chartwise regularity for an open quotient projection. On each of the
indicated open sets the projection is a homeomorphism onto its open image.
The predicate is evaluated in the original manifold's charts on that sheet. -/
def InQuotientCharts {G Q : Type*} [TopologicalSpace G] [TopologicalSpace Q]
    (π : G → Q) (r : G → Prop) : Prop :=
  ∀ x : G, ∃ V : Set G, IsOpen V ∧ x ∈ V ∧ IsOpen (π '' V) ∧
    Set.InjOn π V ∧ ∀ y ∈ V, r y

/-- A finite kernel gives a sheet at every representative. Thus the
canonical quotient regularity criterion is regularity of the pullback. -/
theorem inQuotientCharts_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (N : Subgroup G) [N.Normal]
    (hN : (N : Set G).Finite) (r : G → Prop) :
    InQuotientCharts (QuotientGroup.mk' N) r ↔ ∀ x, r x := by
  constructor
  · intro h x
    obtain ⟨V,_,hx,_,_,hv⟩ := h x
    exact hv x hx
  · intro h x
    let π := QuotientGroup.mk' N
    have op : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
    let B := {z : G | z ∈ N ∧ z ≠ 1}
    have fin : B.Finite := hN.subset fun _ hz => hz.1
    have ho : IsOpen Bᶜ := fin.isClosed.isOpen_compl
    let d := fun z : G × G => z.1⁻¹ * z.2
    have cd : Continuous d := continuous_fst.inv.mul continuous_snd
    have hx : d (x,x) ∈ Bᶜ := by
      change x⁻¹ * x ∈ Bᶜ
      rw [inv_mul_cancel]
      exact fun h' => h'.2 rfl
    obtain ⟨U,hu,W,hw,huw⟩ := mem_nhds_prod_iff.mp
      ((cd.tendsto (x,x)) (ho.mem_nhds hx))
    obtain ⟨V,hv,hvo,hxv⟩ := mem_nhds_iff.mp (inter_mem hu hw)
    refine ⟨V,hvo,hxv,op.isOpenMap V hvo,?_,fun y _ => h y⟩
    intro y hy z hz e
    have hn : y⁻¹ * z ∈ Bᶜ :=
      huw (show (y,z) ∈ U ×ˢ W from ⟨(hv hy).1,(hv hz).2⟩)
    have hm : y⁻¹ * z ∈ N := by
      apply (projection_one N _).mp
      rw [map_mul,map_inv,e,inv_mul_cancel]
    have eq : y⁻¹ * z = 1 := by
      by_contra hne
      exact hn ⟨hm,hne⟩
    calc
      y = y * (y⁻¹ * z) := by rw [eq,mul_one]
      _ = z := mul_inv_cancel_left _ _

private theorem finiteComap {P : Type*} [Group P] (Z L : Subgroup P)
    (hZ : (Z : Set P).Finite) : ((Z.comap L.subtype : Subgroup L) : Set L).Finite := by
  change (L.subtype ⁻¹' (Z : Set P)).Finite
  apply hZ.preimage
  intro x _ y _ h
  exact Subtype.ext h

private theorem normalComap {P : Type*} [Group P] (Z L : Subgroup P)
    (hc : ∀ z ∈ Z, ∀ g : P, g*z = z*g) : (Z.comap L.subtype).Normal := by
  apply normalOfCentral
  intro z hz g
  apply Subtype.ext
  exact hc (L.subtype z) hz (L.subtype g)

/-- The natural inclusion of the subgroup quotient in the ambient quotient. -/
def quotientInclusion {P : Type*} [Group P] (Z : Subgroup P) [Z.Normal]
    (L : Subgroup P) [(Z.comap L.subtype).Normal] :
    (L ⧸ Z.comap L.subtype) →* (P ⧸ Z) :=
  QuotientGroup.lift (Z.comap L.subtype) ((QuotientGroup.mk' Z).comp L.subtype)
    (by
      intro x hx
      change QuotientGroup.mk' Z (L.subtype x) = 1
      exact (projection_one Z _).mpr hx)

/-- Restriction of holomorphic homomorphisms to smooth homomorphisms of
the compact real form, using the canonical charts of both quotients. -/
def restriction (X E F H : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [ChartedSpace E P]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℂ,F) ∞ H]
    (Z : Subgroup P) [Z.Normal] (hZ : (Z : Set P).Finite)
    (L : Subgroup P) [(Z.comap L.subtype).Normal]
    [ChartedSpace X L] [LieGroup 𝓘(ℝ,X) ∞ L]
    (hj : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype) :
    {g : (P ⧸ Z) →* H // InQuotientCharts (QuotientGroup.mk' Z)
      (MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (g.comp (QuotientGroup.mk' Z)))} →
    {f : (L ⧸ Z.comap L.subtype) →* H //
      InQuotientCharts (QuotientGroup.mk' (Z.comap L.subtype))
        (ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ (f.comp (QuotientGroup.mk' (Z.comap L.subtype))))} :=
  fun g => ⟨g.val.comp (quotientInclusion Z L),by
    have hg : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) (g.val.comp (QuotientGroup.mk' Z)) :=
      (inQuotientCharts_iff Z hZ _).mp g.property
    apply (inQuotientCharts_iff (Z.comap L.subtype) (finiteComap Z L hZ) _).mpr
    exact smoothRestriction X E F L hj (g.val.comp (QuotientGroup.mk' Z)) hg⟩

/-- Universal holomorphic extension through a finite central quotient.
The splitting is expressed by bijectivity of the real-form sum in identity
coordinates. The fundamental group hypothesis uses based loop classes.
The conclusion is bijectivity of the actual precomposition map. -/
theorem restriction_bijective
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [SecondCountableTopology P] [ChartedSpace E P]
    [IsManifold 𝓘(ℂ,E) ∞ P] [LieGroup 𝓘(ℂ,E) ∞ P]
    (Z : Subgroup P) (hZ : (Z : Set P).Finite)
    (central : ∀ z ∈ Z, ∀ g : P, g*z = z*g) [ConnectedSpace (P ⧸ Z)]
    (L : Subgroup P) [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace X L] [IsManifold 𝓘(ℝ,X) ∞ L] [LieGroup 𝓘(ℝ,X) ∞ L]
    (hL : (L : Set P) ⊆ connectedComponent (1 : P))
    (hD : (Z : Set P) ∩ connectedComponent (1 : P) ⊆ (L : Set P))
    (hj : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype)
    (hsplit : Function.Bijective (fun z : X × X => differential X E L.subtype z.1 +
      Complex.I • differential X E L.subtype z.2))
    (hpi : OntoFundamentalGroup L)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [SecondCountableTopology H] [ChartedSpace F H]
    [IsManifold 𝓘(ℂ,F) ∞ H] [LieGroup 𝓘(ℂ,F) ∞ H] :
    letI : Z.Normal := normalOfCentral Z central
    letI : (Z.comap L.subtype).Normal := normalComap Z L central
    Function.Bijective (restriction X E F H Z hZ L hj) := by
  letI : Z.Normal := normalOfCentral Z central
  letI : (Z.comap L.subtype).Normal := normalComap Z L central
  let π := QuotientGroup.mk' Z
  let D := Z.comap L.subtype
  let τ := QuotientGroup.mk' D
  have op : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
  have ot : IsOpenQuotientMap τ := QuotientGroup.isOpenQuotientMap_mk
  constructor
  · intro g k e
    have hg : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) (g.val.comp π) :=
      (inQuotientCharts_iff Z hZ _).mp g.property
    have hk : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) (k.val.comp π) :=
      (inQuotientCharts_iff Z hZ _).mp k.property
    have he := congrArg Subtype.val e
    have same (l : L) : (g.val.comp π) (L.subtype l) = (k.val.comp π) (L.subtype l) :=
      DFunLike.congr_fun he (τ l)
    have germ := determinedNearUnit (X := X) (E := E) (F := F)
      L hj hsplit (g.val.comp π) (k.val.comp π) hg hk same
    have near : ∀ᶠ q in 𝓝 (1 : P ⧸ Z), g.val q = k.val q :=
      openNear π op.isOpenMap (fun q => g.val q = k.val q) germ
    apply Subtype.ext
    apply DFunLike.ext
    refine generatedByNeighborhood (fun q => g.val q = k.val q) ?_ near ?_ ?_
    · rw [map_one,map_one]
    · intro x y hx hy
      rw [map_mul,map_mul,hx,hy]
    · intro x hx
      rw [map_inv,map_inv,hx]
  · intro f
    let k : L →* H := f.val.comp τ
    have hk : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ k :=
      (inQuotientCharts_iff D (finiteComap Z L hZ) _).mp f.property
    obtain ⟨U,b,ho,hu,db,hb,hm,hres⟩ :=
      localExtension (X := X) (E := E) (F := F) L hL hj hsplit k hk
    have kernel (x : P) (cx : x ∈ connectedComponent (1 : P)) (px : π x = 1) :
        ∃ l : L, L.subtype l = x ∧ k l = 1 := by
      have xz : x ∈ Z := (projection_one Z x).mp px
      let l : L := ⟨x,hD ⟨xz,cx⟩⟩
      have ld : l ∈ D := xz
      have tl : τ l = 1 := (projection_one D l).mpr ld
      refine ⟨l,rfl,?_⟩
      change f.val (τ l) = 1
      rw [tl,map_one]
    obtain ⟨g,eg,rg⟩ := continueToQuotient E L hpi π op.isOpenMap k kernel
      ho hu hb hm hres
    have dg : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (g.comp π) 1 :=
      db.congr_of_eventuallyEq eg
    have hg : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) (g.comp π) :=
      holomorphicFromUnit E F (g.comp π) dg
    refine ⟨⟨g,(inQuotientCharts_iff Z hZ _).mpr hg⟩,?_⟩
    apply Subtype.ext
    apply DFunLike.ext
    intro y
    obtain ⟨l,rfl⟩ := ot.surjective y
    exact rg l

end ComplexFiberBundle.Algebra.LieGroups.CentralExtension

end
