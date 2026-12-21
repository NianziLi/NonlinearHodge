import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedHiggsReduction
import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedGenerator

/-!
# Horizontal lifts on the associated orbit quotient

The principal connection supplies an actual lift by the quotient
differential of the first paper. Apply the inverse product differential
to obtain a tangent vector at the specified orbit class.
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

open NonlinearHodge.PaperGeometry.AssociatedHiggs

namespace Atlas

variable (C : Atlas D Y) [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

local notation "B" => 𝓘(ℝ,S.model)
local notation "V" => 𝓘(ℝ,Y.model)
local notation "M" => 𝓘(ℝ,S.model × Y.model)
local notation "N" => ModelWithCorners.prod B V

local instance modelReal (K : ComplexManifold.{u})
    [NormedSpace ℝ K.model] [IsScalarTower ℝ ℂ K.model] :
    IsManifold 𝓘(ℝ,K.model) ∞ K.carrier := realAtlasOfComplex _ _

def horizontalLift (Ω : PrincipalConnection D) (x : C.Space) (v : S.model) :
    S.model × Y.model :=
  let s := C.proj x
  let y := (C.product s x).2
  mfderiv N M (C.product s).symm (C.product s x)
    (realLift D Y Ω s (C.frame s) y v (trivialize D Y s (C.frame s) y))

theorem velocity_lift (Ω : PrincipalConnection D) (x : C.Space) (v : S.model) :
    let s := C.proj x
    let y := (C.product s x).2
    C.velocity ℝ s x (C.horizontalLift Ω x v) =
      (v,tau (localAction G Y y) 0 (sectionForm D Ω s (C.frame s) v)) := by
  intro s y
  have hx : x ∈ (C.product s).source := C.product_cover x
  have he := (C.product_diff ℝ s).comp_symm_deriv ((C.product s).map_source hx)
  rw [(C.product s).left_inv hx] at he
  have h := realLift_value D Y Ω C.action s (C.frame s) y v 0 (zero_mem_centeredTarget Y y)
  rw [decode_zero] at h
  exact (DFunLike.congr_fun he
    (realLift D Y Ω s (C.frame s) y v (trivialize D Y s (C.frame s) y))).trans h

theorem lift_proj (Ω : PrincipalConnection D) (x : C.Space) (v : S.model) :
    mfderiv M B C.proj x (C.horizontalLift Ω x v) = v := by
  exact (C.velocity_fst ℝ _ (C.product_cover x) _).symm.trans
    (congrArg Prod.fst (C.velocity_lift Ω x v))

end Atlas


section Reduction
variable {H : ComplexManifold.{u}} {Q F : Type u} [Group H.carrier]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]
    {A : Principal S H Q F} (R : Reduction A D)

local notation "IG" => 𝓘(ℂ,G.model)
local notation "IH" => 𝓘(ℂ,H.model)

/-- The principal connection restricts to the reduction. -/
def Reduction.Preserves (Ω : PrincipalConnection D) : Prop :=
  ∀ (p : Q) (u : TangentSpace 𝓘(ℝ,F) p),
    ∃ a : H.model, mfderiv IH IG R.group 1 a =
      Ω.omega (R.map p) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) R.map p u)

theorem Reduction.sectionForm_reduced (Ω : PrincipalConnection D) (hΩ : R.Preserves Ω)
    (s : S.carrier) (c : Frame A s) (v : S.model) :
    ∃ a : H.model, mfderiv IH IG R.group 1 a = sectionForm D Ω s (R.adapted c) v := by
  have hd := (c.smooth_sec.contMDiffAt (c.open_dom.mem_nhds c.mem)).mdifferentiableAt (by simp)
  obtain ⟨a,ha⟩ := hΩ (c.sec s) (mfderiv 𝓘(ℝ,S.model) 𝓘(ℝ,F) c.sec s v)
  have he := mfderiv_comp s (R.smooth.mdifferentiable (by simp) (c.sec s)) hd
  refine ⟨a,ha.trans ?_⟩
  exact congrArg (Ω.omega (R.map (c.sec s))) (DFunLike.congr_fun he.symm v)

namespace Reduction.FiberMap

variable {Z : ComplexManifold.{u}} [MulAction H.carrier Z.carrier]
    [NormedSpace ℝ Z.model] [IsScalarTower ℝ ℂ Z.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    {R} (i : R.FiberMap Z Y) (C : Atlas A Z) (ha : HolomorphicAction G Y)

local notation "B" => 𝓘(ℝ,S.model)
local notation "V" => 𝓘(ℝ,Z.model)
local notation "W" => 𝓘(ℝ,Y.model)
local notation "M" => 𝓘(ℝ,S.model × Z.model)
local notation "N" => 𝓘(ℝ,S.model × Y.model)

local instance realManifold (K : ComplexManifold.{u})
    [NormedSpace ℝ K.model] [IsScalarTower ℝ ℂ K.model] :
    IsManifold 𝓘(ℝ,K.model) ∞ K.carrier := realAtlasOfComplex _ _

include C ha in
theorem related (z : Z.carrier) (b : H.model) :
    mfderiv V W i.incl z (tau (localAction H Z z) 0 b) =
      tau (localAction G Y (i.incl z)) 0 (mfderiv IH IG R.group 1 b) := by
  let d : Z.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) i.incl z
  have hr := (smooth_of_complex (holomorphic_smooth i.hol)).mdifferentiable (by simp)
  refine (real_mfderiv_complex (i.hol z) (hr z) _).trans ?_
  refine (congrArg d (tau_center C.action z b)).trans ?_
  refine (map_neg d _).trans ?_
  exact (congrArg (fun w : Y.model => -w) (i.orbit_related C ha z b)).trans
    (tau_center ha (i.incl z) (mfderiv IH IG R.group 1 b)).symm


/-- Any principal connection restricting to the reduction has tangent
associated horizontal lifts. No flatness is needed for this step. -/
theorem horizontal_tangent (Ω : PrincipalConnection D) (hΩ : R.Preserves Ω)
    (x : C.Space) (v : S.model) :
    ∃ u, mfderiv M B C.proj x u = v ∧
      mfderiv M N (i.induced C ha) x u =
        (R.ambient C ha).horizontalLift Ω (i.induced C ha x) v := by
  let T := R.ambient C ha
  let y := i.induced C ha x
  let s := C.proj x
  let z := (C.product s x).2
  have hx : C.proj x ∈ (R.adapted (C.frame s)).dom := (R.adapted (C.frame s)).mem
  have hp : T.proj y = s := i.over C ha x
  have hy : y ∈ (T.product s).source := by
    change T.proj y ∈ (R.adapted (C.frame s)).dom
    rwa [hp]
  have he : T.product s y = (s,i.incl z) := i.induced_product C ha s hx
  have h := T.velocity_lift Ω y v
  dsimp only at h
  rw [hp,he] at h
  obtain ⟨b,hb⟩ := R.sectionForm_reduced Ω hΩ s (C.frame s) v
  obtain ⟨u,hu⟩ := (C.velocity_bijective ℝ s (C.product_cover x)).2
    (v,tau (localAction H Z z) 0 b)
  refine ⟨u,(C.velocity_fst ℝ s (C.product_cover x) u).symm.trans (congrArg Prod.fst hu),
    (T.velocity_bijective ℝ s hy).1 ?_⟩
  have hr := (smooth_of_complex (holomorphic_smooth i.hol)).mdifferentiable (by simp)
  refine (i.velocity_induced C ha ℝ hr s hx u).trans (Eq.trans ?_ h.symm)
  rw [hu]
  refine Prod.ext rfl ?_
  exact (i.related C ha z b).trans (congrArg (tau (localAction G Y (i.incl z)) 0) hb)


theorem smooth_induced : ContMDiff M N ∞ (i.induced C ha) := by
  intro x
  let _ : ChartedSpace (S.model × Z.model) (S.carrier × Z.carrier) :=
    prodChartedSpace S.model S.carrier Z.model Z.carrier
  let _ : ChartedSpace (S.model × Y.model) (S.carrier × Y.carrier) :=
    prodChartedSpace S.model S.carrier Y.model Y.carrier
  let s := C.proj x
  have hx : x ∈ (C.product s).source := C.product_cover x
  have hy : Prod.map id i.incl (C.product s x) ∈ ((R.ambient C ha).product s).target :=
    ⟨(R.adapted (C.frame s)).mem,mem_univ _⟩
  have h : ContMDiff M N ∞ (Prod.map (id : S.carrier → S.carrier) i.incl) := by
    rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk ((smooth_of_complex (holomorphic_smooth i.hol)).comp contMDiff_snd)
  have hd := (h _).comp x (C.forward ℝ s hx)
  have hk := (R.ambient C ha).inverse ℝ s hy
  exact (hk.comp x hd).congr_of_eventuallyEq (i.induced_germ C ha s hx)


/-- Proposition 5.19 for the actual quotient inclusion. The result
applies to every restricting connection, hence also to flat ones. -/
theorem associatedFlatSubfibration [Nonempty Z.carrier]
    (hdi : ∀ z, Function.Injective (mfderiv 𝓘(ℂ,Z.model) 𝓘(ℂ,Y.model) i.incl z))
    (Ω : PrincipalConnection D) (hΩ : R.Preserves Ω) :
    Function.Surjective C.proj ∧ ContMDiff M B ∞ C.proj ∧
    (∀ x, Function.Surjective (mfderiv M B C.proj x)) ∧
    (R.ambient C ha).proj ∘ i.induced C ha = C.proj ∧
    ContMDiff M N ∞ (i.induced C ha) ∧
    (∀ x, Function.Injective (mfderiv M N (i.induced C ha) x)) ∧
    (∀ (x : C.Space) (v : S.model), ∃ u, mfderiv M B C.proj x u = v ∧
      mfderiv M N (i.induced C ha) x u =
        (R.ambient C ha).horizontalLift Ω (i.induced C ha x) v) := by
  have hr := (smooth_of_complex (holomorphic_smooth i.hol)).mdifferentiable (by simp)
  have hd (z : Z.carrier) : Function.Injective (mfderiv V W i.incl z) := by
    intro a b h
    exact hdi z ((real_mfderiv_complex (i.hol z) (hr z) a).symm.trans
      (h.trans (real_mfderiv_complex (i.hol z) (hr z) b)))
  exact ⟨projection_surjective A Z,C.smooth_proj,C.submersion ℝ,funext (i.over C ha),
    i.smooth_induced C ha,i.immersion C ha ℝ hr hd,i.horizontal_tangent C ha Ω hΩ⟩

end Reduction.FiberMap
end Reduction
end NonlinearBKNMorphism.Subfibrations.Associated
