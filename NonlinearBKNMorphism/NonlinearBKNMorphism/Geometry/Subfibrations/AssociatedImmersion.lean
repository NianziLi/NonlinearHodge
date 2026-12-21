import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedReduction

/-!
# The differential of the inclusion of associated bundles

The product parameter at a point identifies both tangent spaces
by continuous linear equivalences. In these coordinates the
differential of the global map is exactly the identity times the
fiber differential. The statements hold in the real smooth and
the complex holomorphic categories.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G H : ComplexManifold.{u}} {P E Q F : Type u}
    [Group G.carrier] [Group H.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} {D : Principal S G P E}

variable {Y Z : ComplexManifold.{u}}
    [MulAction G.carrier Y.carrier] [MulAction H.carrier Z.carrier]

namespace Atlas

variable (C : Atlas A Z) (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 S.model] [NormedSpace 𝕜 Z.model]
    [IsManifold 𝓘(𝕜,S.model) ∞ S.carrier] [IsManifold 𝓘(𝕜,Z.model) ∞ Z.carrier]
    [IsManifold 𝓘(𝕜,S.model × Z.model) ∞ C.Space]

local notation "B" => 𝓘(𝕜,S.model)
local notation "V" => 𝓘(𝕜,Z.model)
local notation "M" => 𝓘(𝕜,S.model × Z.model)
local notation "N" => ModelWithCorners.prod B V

theorem product_diff (s : S.carrier) : (C.product s).MDifferentiable M N := by
  let _ : ChartedSpace (S.model × Z.model) (S.carrier × Z.carrier) :=
    prodChartedSpace S.model S.carrier Z.model Z.carrier
  rw [← modelWithCornersSelf_prod]
  exact ⟨fun _ hx => ((C.forward 𝕜 s hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    fun _ hz => ((C.inverse 𝕜 s hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩

def velocity (s : S.carrier) (x : C.Space) :
    S.model × Z.model →L[𝕜] S.model × Z.model := mfderiv M N (C.product s) x

theorem velocity_bijective (s : S.carrier) {x : C.Space} (hx : x ∈ (C.product s).source) :
    Function.Bijective (C.velocity 𝕜 s x) :=
  (C.product_diff 𝕜 s).mfderiv_bijective hx

theorem velocity_fst (s : S.carrier) {x : C.Space} (hx : x ∈ (C.product s).source)
    (v : S.model × Z.model) :
    (C.velocity 𝕜 s x v).1 = mfderiv M B C.proj x v := by
  have h := (hasMFDerivAt_fst (I := B) (I' := V) (C.product s x)).comp x
    ((C.product_diff 𝕜 s).mdifferentiableAt hx).hasMFDerivAt
  exact (DFunLike.congr_fun h.mfderiv v).symm

theorem submersion (x : C.Space) : Function.Surjective (mfderiv M B C.proj x) := by
  intro v
  obtain ⟨a,ha⟩ := (C.velocity_bijective 𝕜 _ (C.product_cover x)).2 (v,0)
  exact ⟨a,(C.velocity_fst 𝕜 _ (C.product_cover x) a).symm.trans (congrArg Prod.fst ha)⟩

end Atlas


namespace Reduction.FiberMap

variable {R : Reduction A D} (i : R.FiberMap Z Y) (C : Atlas A Z)
    (ha : HolomorphicAction G Y) (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 S.model] [NormedSpace 𝕜 Z.model] [NormedSpace 𝕜 Y.model]
    [IsManifold 𝓘(𝕜,S.model) ∞ S.carrier] [IsManifold 𝓘(𝕜,Z.model) ∞ Z.carrier]
    [IsManifold 𝓘(𝕜,Y.model) ∞ Y.carrier]
    [IsManifold 𝓘(𝕜,S.model × Z.model) ∞ C.Space]
    [IsManifold 𝓘(𝕜,S.model × Y.model) ∞ (R.ambient C ha).Space]

local notation "B" => 𝓘(𝕜,S.model)
local notation "V" => 𝓘(𝕜,Z.model)
local notation "W" => 𝓘(𝕜,Y.model)
local notation "M" => 𝓘(𝕜,S.model × Z.model)
local notation "N" => 𝓘(𝕜,S.model × Y.model)
local notation "M'" => ModelWithCorners.prod B V
local notation "N'" => ModelWithCorners.prod B W

theorem differentiable (hi : MDifferentiable V W i.incl) :
    MDifferentiable M N (i.induced C ha) := by
  intro x
  let s := C.proj x
  have hx : x ∈ (C.product s).source := C.product_cover x
  have hy : Prod.map id i.incl (C.product s x) ∈ ((R.ambient C ha).product s).target :=
    ⟨(R.adapted (C.frame s)).mem,mem_univ _⟩
  have h : MDifferentiable M' N' (Prod.map (id : S.carrier → S.carrier) i.incl) :=
    mdifferentiable_fst.prodMk (hi.comp mdifferentiable_snd)
  have hd := (h _).comp x ((C.product_diff 𝕜 s).mdifferentiableAt hx)
  have hk := ((R.ambient C ha).product_diff 𝕜 s).mdifferentiableAt_symm hy
  exact (hk.comp x hd).congr_of_eventuallyEq (i.induced_germ C ha s hx)

theorem velocity_induced (hi : MDifferentiable V W i.incl) (s : S.carrier) {x : C.Space}
    (hx : C.proj x ∈ (R.adapted (C.frame s)).dom) (v : S.model × Z.model) :
    (R.ambient C ha).velocity 𝕜 s (i.induced C ha x) (mfderiv M N (i.induced C ha) x v) =
      ((C.velocity 𝕜 s x v).1,
       mfderiv V W i.incl (C.product s x).2 (C.velocity 𝕜 s x v).2) := by
  let u := i.induced C ha
  let a := C.product s
  let b := (R.ambient C ha).product s
  have hy : u x ∈ b.source := by
    change (R.ambient C ha).proj (i.induced C ha x) ∈ (R.adapted (C.frame s)).dom
    rwa [i.over]
  have ha' : x ∈ a.source := hx.1
  have hb : MDifferentiableAt M N u x := i.differentiable C ha 𝕜 hi x
  have heq : b ∘ u =ᶠ[𝓝 x] Prod.map id i.incl ∘ a := by
    have hd : x ∈ C.proj ⁻¹' (R.adapted (C.frame s)).dom := hx
    have ho : IsOpen (C.proj ⁻¹' (R.adapted (C.frame s)).dom) :=
      (R.adapted (C.frame s)).open_dom.preimage (continuous_projection A Z)
    filter_upwards [ho.eventually_mem hd] with z hz
    exact i.induced_product C ha s hz
  have h₁ := (((R.ambient C ha).product_diff 𝕜 s).mdifferentiableAt hy).hasMFDerivAt.comp x
    hb.hasMFDerivAt
  have hp := (hasMFDerivAt_fst (I := B) (I' := V) (a x)).prodMk
    ((hi _).hasMFDerivAt.comp (a x) (hasMFDerivAt_snd (I := B) (I' := V) (a x)))
  have h₂ := hp.comp x ((C.product_diff 𝕜 s).mdifferentiableAt ha').hasMFDerivAt
  exact DFunLike.congr_fun (h₁.mfderiv.symm.trans (h₂.congr_of_eventuallyEq heq).mfderiv) v


theorem immersion (hi : MDifferentiable V W i.incl)
    (hd : ∀ z, Function.Injective (mfderiv V W i.incl z)) (x : C.Space) :
    Function.Injective (mfderiv M N (i.induced C ha) x) := by
  intro u v h
  let s := C.proj x
  have hx : C.proj x ∈ (R.adapted (C.frame s)).dom := (R.adapted (C.frame s)).mem
  have he := (i.velocity_induced C ha 𝕜 hi s hx u).symm.trans
    ((congrArg ((R.ambient C ha).velocity 𝕜 s (i.induced C ha x)) h).trans
      (i.velocity_induced C ha 𝕜 hi s hx v))
  apply (C.velocity_bijective 𝕜 s (C.product_cover x)).1
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext h₁ (hd _ h₂)

/-- A vector on the actual target is tangent to the induced map iff
its fiber component lies in the tangent image of the original inclusion. -/
theorem tangent_iff (hi : MDifferentiable V W i.incl) (s : S.carrier) {x : C.Space}
    (hx : C.proj x ∈ (R.adapted (C.frame s)).dom) (w : S.model × Y.model) :
    (∃ v, mfderiv M N (i.induced C ha) x v = w) ↔
      ∃ b, mfderiv V W i.incl (C.product s x).2 b =
        ((R.ambient C ha).velocity 𝕜 s (i.induced C ha x) w).2 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(C.velocity 𝕜 s x v).2,congrArg Prod.snd
      (i.velocity_induced C ha 𝕜 hi s hx v).symm⟩
  · rintro ⟨b,hb⟩
    let e := (R.ambient C ha).velocity 𝕜 s (i.induced C ha x)
    have hy : i.induced C ha x ∈ ((R.ambient C ha).product s).source := by
      change (R.ambient C ha).proj (i.induced C ha x) ∈ (R.adapted (C.frame s)).dom
      rwa [i.over]
    obtain ⟨v,hv⟩ := (C.velocity_bijective 𝕜 s (show x ∈ (C.product s).source from hx.1)).2
      ((e w).1,b)
    refine ⟨v,((R.ambient C ha).velocity_bijective 𝕜 s hy).1 ?_⟩
    exact (i.velocity_induced C ha 𝕜 hi s hx v).trans (by
      rw [hv]
      exact Prod.ext rfl hb)


theorem vertical_tangent (hi : MDifferentiable V W i.incl) (s : S.carrier) {x : C.Space}
    (hx : C.proj x ∈ (R.adapted (C.frame s)).dom) (w : S.model × Y.model)
    (hp : mfderiv N B (R.ambient C ha).proj (i.induced C ha x) w = 0)
    (h : ∃ b, mfderiv V W i.incl (C.product s x).2 b =
        ((R.ambient C ha).velocity 𝕜 s (i.induced C ha x) w).2) :
    ∃ v, mfderiv M B C.proj x v = 0 ∧ mfderiv M N (i.induced C ha) x v = w := by
  obtain ⟨v,rfl⟩ := (i.tangent_iff C ha 𝕜 hi s hx w).mpr h
  have hy : i.induced C ha x ∈ ((R.ambient C ha).product s).source := by
    change (R.ambient C ha).proj (i.induced C ha x) ∈ (R.adapted (C.frame s)).dom
    rwa [i.over]
  refine ⟨v,?_,rfl⟩
  have hv := congrArg Prod.fst (i.velocity_induced C ha 𝕜 hi s hx v)
  exact (C.velocity_fst 𝕜 s (show x ∈ (C.product s).source from hx.1) v).symm.trans
    (hv.symm.trans (((R.ambient C ha).velocity_fst 𝕜 s hy _).trans hp))

end Reduction.FiberMap
end NonlinearBKNMorphism.Subfibrations.Associated
