import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedImmersedFamily

/-!
# Fibers of the associated sub-fibration, including relative dimension zero

The parameterization of a geometric fiber is a homeomorphism and a
holomorphic immersion into the total space. Under these parameterizations
the map on fibers is the given closed holomorphic embedding. For a connected
zero-dimensional typical fiber the bundle projection is biholomorphic.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G : ComplexManifold.{u}} {P E : Type u}
    [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    {D : Principal S G P E} {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]


namespace Atlas

variable (C : Atlas D Y)
local notation "B" => 𝓘(ℂ,S.model)
local notation "V" => 𝓘(ℂ,Y.model)
local notation "M" => 𝓘(ℂ,S.model × Y.model)
local notation "N" => ModelWithCorners.prod B V

def fiber (s : S.carrier) : Y.carrier ≃ₜ {x : C.Space // C.proj x = s} where
  toFun y := ⟨(C.product s).symm (s,y),C.project_inverse s (s,y) (C.frame s).mem⟩
  invFun x := (C.product s x.1).2
  left_inv y := congrArg Prod.snd ((C.product s).right_inv
    (show (s,y) ∈ (C.product s).target from ⟨(C.frame s).mem,mem_univ _⟩))
  right_inv x := by
    have hm : x.1 ∈ (C.product s).source :=
      (C.product_source _ _).mpr (by rw [x.2]; exact (C.frame s).mem)
    apply Subtype.ext
    change (C.product s).symm (s,(C.product s x.1).2) = x.1
    have he : (s,(C.product s x.1).2) = C.product s x.1 := Prod.ext x.2.symm rfl
    rw [he]
    exact (C.product s).left_inv hm
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (C.product s).continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨(C.frame s).mem,mem_univ _⟩)
  continuous_invFun := by
    apply Continuous.snd
    exact (C.product s).continuousOn.comp_continuous continuous_subtype_val (fun x =>
      (C.product_source _ _).mpr (by rw [x.2]; exact (C.frame s).mem))

def includeFiber (s : S.carrier) (y : Y.carrier) : C.Space := (C.fiber s y).1

theorem fiber_proj (s : S.carrier) (y : Y.carrier) : C.proj (C.includeFiber s y) = s :=
  (C.fiber s y).2

theorem fiber_product (s : S.carrier) (y : Y.carrier) :
    C.product s (C.includeFiber s y) = (s,y) :=
  (C.product s).right_inv (show (s,y) ∈ (C.product s).target from
    ⟨(C.frame s).mem,mem_univ _⟩)


variable [C.Holomorphic]

theorem fiber_hol (s : S.carrier) : MDifferentiable V M (C.includeFiber s) := by
  intro y
  have h : MDifferentiableAt N M (C.product s).symm (s,y) := by
    let _ : ChartedSpace (S.model × Y.model) (S.carrier × Y.carrier) :=
      prodChartedSpace S.model S.carrier Y.model Y.carrier
    rw [← modelWithCornersSelf_prod]
    exact (C.inverse ℂ s (show (s,y) ∈ (C.product s).target from
      ⟨(C.frame s).mem,mem_univ _⟩)).mdifferentiableAt (by simp)
  exact h.comp y (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

theorem fiber_immersion (s : S.carrier) (y : Y.carrier) :
    Function.Injective (mfderiv V M (C.includeFiber s) y) := by
  have hx : C.includeFiber s y ∈ (C.product s).source :=
    (C.product s).map_target (show (s,y) ∈ (C.product s).target from
      ⟨(C.frame s).mem,mem_univ _⟩)
  have h : MDifferentiableAt M N (C.product s) (C.includeFiber s y) :=
    (C.product_diff ℂ s).mdifferentiableAt hx
  have hi : HasMFDerivAt V N (fun z => (s,z)) y
      (ContinuousLinearMap.inr ℂ S.model Y.model) :=
    (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id _)
  have he : (C.product s) ∘ C.includeFiber s = fun z => (s,z) := funext (C.fiber_product s)
  have hd := mfderiv_comp y h (C.fiber_hol s y)
  rw [he,hi.mfderiv] at hd
  intro a b hab
  have hd' := congrArg (mfderiv M N (C.product s) (C.includeFiber s y)) hab
  exact congrArg Prod.snd ((DFunLike.congr_fun hd a).trans
    (hd'.trans (DFunLike.congr_fun hd b).symm))


end Atlas

/-- A connected zero-dimensional manifold consists of at most one point. -/
theorem pointFiber (Y : ComplexManifold.{u}) [PreconnectedSpace Y.carrier]
    (h : Module.finrank ℂ Y.model = 0) : Subsingleton Y.carrier := by
  have h₀ : Subsingleton Y.model := Module.finrank_zero_iff.mp h
  have h₁ : DiscreteTopology Y.carrier := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro y
    let e := chartAt Y.model y
    have hy : y ∈ e.source := mem_chart_source _ _
    have he : e.source = {y} := by
      ext z
      exact ⟨fun hz => e.injOn hz hy (h₀.elim _ _),fun hz => (Set.mem_singleton_iff.mp hz).symm ▸ hy⟩
    exact he ▸ e.open_source
  exact ⟨fun x y => isPreconnected_univ.subsingleton (mem_univ x) (mem_univ y)⟩

namespace Atlas

variable (C : Atlas D Y) [C.Holomorphic]

local notation "B" => 𝓘(ℂ,S.model)
local notation "M" => 𝓘(ℂ,S.model × Y.model)
local notation "N" => ModelWithCorners.prod B 𝓘(ℂ,Y.model)

theorem zero_dimensional [ConnectedSpace Y.carrier] (h : Module.finrank ℂ Y.model = 0) :
    ∃ e : C.Space ≃ₜ S.carrier, (e : C.Space → S.carrier) = C.proj ∧
      MDifferentiable M B e ∧ MDifferentiable B M e.symm := by
  have h₀ := pointFiber Y h
  have hinj : Function.Injective C.proj := by
    intro x y hxy
    let s := C.proj x
    have e : (⟨x,rfl⟩ : {z : C.Space // C.proj z = s}) = ⟨y,hxy.symm⟩ :=
      (C.fiber s).symm.injective (h₀.elim _ _)
    exact congrArg Subtype.val e
  let y := Classical.arbitrary Y.carrier
  let g := fun s : S.carrier => C.includeFiber s y
  have hr : Function.RightInverse g C.proj := fun s => C.fiber_proj s y
  have hl : Function.LeftInverse g C.proj := fun x => hinj (hr _)
  have hg : MDifferentiable B M g := by
    intro s
    have hx : (s,y) ∈ (C.product s).target := ⟨(C.frame s).mem,mem_univ _⟩
    have hi : MDifferentiableAt N M (C.product s).symm (s,y) :=
      (C.product_diff ℂ s).symm.mdifferentiableAt hx
    have hj : MDifferentiableAt B N (fun b => (b,y)) s :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    refine (hi.comp s hj).congr_of_eventuallyEq ?_
    filter_upwards [(C.frame s).open_dom.eventually_mem (C.frame s).mem] with b hb
    exact hinj ((hr b).trans (C.project_inverse s (b,y) hb).symm)
  exact ⟨⟨⟨C.proj,g,hl,hr⟩,C.holomorphic_proj.continuous,hg.continuous⟩,
    rfl,C.holomorphic_proj,hg⟩

end Atlas


variable {H : ComplexManifold.{u}} {Q F : Type u} [Group H.carrier]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {R : Reduction A D}
    {Z : ComplexManifold.{u}}

namespace Reduction.FiberMap

variable [MulAction H.carrier Z.carrier] (i : R.FiberMap Z Y) (C : Atlas A Z) (ha : HolomorphicAction G Y)

theorem include_commutes (s : S.carrier) (z : Z.carrier) :
    i.induced C ha (C.includeFiber s z) =
      (R.ambient C ha).includeFiber s (i.incl z) := by
  let T := R.ambient C ha
  have hx : C.proj (C.includeFiber s z) ∈ (R.adapted (C.frame s)).dom := by
    rw [C.fiber_proj]
    exact (R.adapted (C.frame s)).mem
  have hy : i.induced C ha (C.includeFiber s z) ∈ (T.product s).source := by
    rw [T.product_source]
    rw [i.over]
    exact hx
  have ht : T.includeFiber s (i.incl z) ∈ (T.product s).source := by
    rw [T.product_source,T.fiber_proj]
    exact (R.adapted (C.frame s)).mem
  apply (T.product s).injOn hy ht
  exact (i.induced_product C ha s hx).trans (by
    rw [C.fiber_proj,C.fiber_product]
    exact (T.fiber_product _ _).symm)

theorem fiber_coordinates (s : S.carrier) :
    (fun z => ((R.ambient C ha).fiber s).symm
      ⟨i.induced C ha (C.includeFiber s z),(i.over C ha _).trans (C.fiber_proj s z)⟩) =
      i.incl := by
  funext z
  apply ((R.ambient C ha).fiber s).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (i.include_commutes C ha s z)

theorem dimensions [Nonempty Z.carrier]
    (hi : ∀ z, Function.Injective (mfderiv 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) i.incl z)) :
    Module.finrank ℂ (S.model × Z.model) =
      Module.finrank ℂ S.model + Module.finrank ℂ Z.model ∧
    Module.finrank ℂ Z.model ≤ Module.finrank ℂ Y.model := by
  obtain ⟨z⟩ := ‹Nonempty Z.carrier›
  exact ⟨Module.finrank_prod,
    LinearMap.finrank_le_finrank_of_injective (f := (show Z.model →L[ℂ] Y.model from
      mfderiv 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model)
      i.incl z).toLinearMap) (hi z)⟩


theorem closed [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [NormedSpace ℝ Z.model] [IsScalarTower ℝ ℂ Z.model]
    (hi : Topology.IsClosedEmbedding i.incl) :
    Topology.IsClosedEmbedding (i.induced C ha) := by
  let T := R.ambient C ha
  have he : Topology.IsClosedEmbedding (Prod.map (id : S.carrier → S.carrier) i.incl) :=
    Topology.IsClosedEmbedding.id.prodMap hi
  have hm : IsClosedMap (i.induced C ha) := by
    intro K hK
    rw [isClosed_iff_frequently]
    intro x hx
    let s := T.proj x
    let e := C.product s
    let f := T.product s
    let D₀ := e '' (K ∩ e.source)
    have hs : x ∈ f.source := T.product_cover x
    have hs' : ∀ᶠ z in 𝓝 x, z ∈ f.source := f.open_source.eventually_mem hs
    have hf := f.continuousAt hs
    have H : f x ∈ Prod.map (id : S.carrier → S.carrier) i.incl '' closure D₀ := by
      refine (he.isClosedMap _ isClosed_closure).mem_of_frequently_of_tendsto ?_ hf
      refine (hx.and_eventually hs').mono ?_
      rintro _ ⟨⟨z,hz,rfl⟩,hy⟩
      have hd : C.proj z ∈ (R.adapted (C.frame s)).dom := by
        rw [← i.over C ha z]
        exact hy
      exact ⟨e z,subset_closure ⟨z,⟨hz,hd.1⟩,rfl⟩,(i.induced_product C ha s hd).symm⟩
    obtain ⟨⟨b,z⟩,hz,hy⟩ := H
    have hb : b = s := congrArg Prod.fst hy
    subst b
    have h₀ : (s,z) ∈ e.target := ⟨(C.frame s).mem,mem_univ _⟩
    have h₁ : e.symm (s,z) ∈ K := by
      refine hK.mem_of_frequently_of_tendsto ?_ (e.symm.continuousAt h₀)
      refine (mem_closure_iff_frequently.mp hz).mono ?_
      rintro _ ⟨w,⟨hw,hw'⟩,rfl⟩
      rwa [e.left_inv hw']
    refine ⟨e.symm (s,z),h₁,?_⟩
    exact (i.include_commutes C ha s z).trans
      ((congrArg f.symm hy).trans (f.left_inv hs))
  exact .of_continuous_injective_isClosedMap (i.smooth_induced C ha).continuous
    (i.injective C ha hi.injective) hm

end Reduction.FiberMap

namespace Reduction.StableFiber

open scoped Pointwise

/-- The manuscript hypothesis identifies the subgroup with the setwise
stabilizer. Containment already suffices to construct the restriction. -/
def ofStabilizer (R : Reduction A D) (j : Z.carrier → Y.carrier)
    (hj : MDifferentiable 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) j)
    (hcl : Topology.IsClosedEmbedding j)
    (hdi : ∀ z, Function.Injective (mfderiv 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) j z))
    (hR : Set.range R.group ⊆ MulAction.stabilizer G.carrier (range j)) :
    R.StableFiber Z Y where
  incl := j
  hol := hj
  closed := hcl
  immersion := hdi
  stable h z := by
    have he : R.group h • range j = range j :=
      MulAction.mem_stabilizer_iff.mp (hR ⟨h,rfl⟩)
    have hx : R.group h • j z ∈ R.group h • range j :=
      Set.smul_mem_smul_set (Set.mem_range_self z)
    exact he ▸ hx

local instance subfamilyReal (B : ComplexManifold.{u})
    [NormedSpace ℝ B.model] [IsScalarTower ℝ ℂ B.model] :
    IsManifold 𝓘(ℝ,B.model) ∞ B.carrier := realAtlasOfComplex _ _

local instance subfamilyFinite (B : ComplexManifold.{u})
    [NormedSpace ℝ B.model] [IsScalarTower ℝ ℂ B.model] :
    FiniteDimensional ℝ B.model := Module.Finite.trans ℂ B.model

variable [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [NormedSpace ℝ Z.model] [IsScalarTower ℝ ℂ Z.model]
    [ConnectedSpace Z.carrier] (i : R.StableFiber Z Y)

/-- The associated family of Propositions 5.17 and 5.19. The last two
clauses concern the actual tensor and the descended connection. -/
theorem subfibration (ha : HolomorphicAction G Y) (c : ∀ s, Frame A s)
    (hc : ∀ s t, MDifferentiableOn 𝓘(ℂ,S.model) 𝓘(ℂ,H.model)
      ((c t).coord ∘ (c s).sec) ((c s).dom ∩ (c t).dom)) :
    let _ := i.action
    let _ : Nonempty Y.carrier := ⟨i.incl (Classical.arbitrary Z.carrier)⟩
    let C := i.source ha c
    let _ : C.Holomorphic := ⟨hc⟩
    let T := R.ambient C ha
    let fam := i.fiberMap.family C ha i.immersion
    Topology.IsClosedEmbedding fam.u ∧
    Module.finrank ℂ (S.model × Z.model) =
      Module.finrank ℂ S.model + Module.finrank ℂ Z.model ∧
    Module.finrank ℂ Z.model ≤ Module.finrank ℂ Y.model ∧
    (∀ s z, fam.u (C.includeFiber s z) = T.includeFiber s (i.incl z)) ∧
    (Module.finrank ℂ Z.model = 0 → ∃ e : C.Space ≃ₜ S.carrier,
      (e : C.Space → S.carrier) = C.proj ∧
      MDifferentiable 𝓘(ℂ,S.model × Z.model) 𝓘(ℂ,S.model) e ∧
      MDifferentiable 𝓘(ℂ,S.model) 𝓘(ℂ,S.model × Z.model) e.symm) ∧
    (∀ Φ : T.PrincipalField, (∀ (s : S.carrier) (v : S.model), ∃ b : H.model,
      mfderiv 𝓘(ℂ,H.model) 𝓘(ℂ,G.model) R.group 1 b = Φ.parameter s s v) →
        fam.IsHiggs (T.tensor Φ)) ∧
    (∀ Ω : PrincipalConnection D, R.Preserves Ω → fam.IsFlat (T.splitting Ω)) := by
  let _ := i.action
  let _ : Nonempty Y.carrier := ⟨i.incl (Classical.arbitrary Z.carrier)⟩
  let C := i.source ha c
  let _ : C.Holomorphic := ⟨hc⟩
  have hd := i.fiberMap.dimensions i.immersion
  exact ⟨i.fiberMap.closed C ha i.closed,hd.1,hd.2,i.fiberMap.include_commutes C ha,
    C.zero_dimensional,i.fiberMap.family_higgs C ha i.immersion,
    i.fiberMap.family_flat C ha i.immersion⟩

end Reduction.StableFiber
end NonlinearBKNMorphism.Subfibrations.Associated
