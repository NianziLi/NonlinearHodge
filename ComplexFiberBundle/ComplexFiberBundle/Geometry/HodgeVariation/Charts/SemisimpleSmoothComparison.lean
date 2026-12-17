import ComplexFiberBundle.Analysis.ComplexAnalysis.HolomorphicManifoldRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Diffeomorph

/-! # The smooth comparison over the base in Lemma 6.31 -/

noncomputable section
open Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

section Linear
variable {E F B : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup B] [Module ℝ B]

/-- A linear map over the identity of the base is bijective if the induced
map on the vertical kernels is bijective and the base projection is onto. -/
theorem bijective_of_vertical_bijective (p : E →ₗ[ℝ] B) (D : E →ₗ[ℝ] B × F)
    (over : ∀ v, (D v).1 = p v) (onto : Function.Surjective p)
    (fiber : Function.Bijective (fun v : LinearMap.ker p => (D v.val).2)) :
    Function.Bijective D := by
  constructor
  · intro v w h
    have hb : p (v - w) = 0 := by
      rw [map_sub, ← over, ← over,h,sub_self]
    let z : LinearMap.ker p := ⟨v - w,hb⟩
    have hz : (D z.val).2 = (D (0 : LinearMap.ker p).val).2 := by
      change (D (v - w)).2 = (D 0).2
      rw [map_sub,h,sub_self,map_zero]
    exact sub_eq_zero.mp (congrArg Subtype.val (fiber.injective hz))
  · rintro ⟨b,w⟩
    obtain ⟨v,hv⟩ := onto b
    obtain ⟨u,hu⟩ := fiber.surjective (w - (D v).2)
    refine ⟨v + u.val,Prod.ext ?_ ?_⟩
    · rw [over,map_add,hv,LinearMap.map_coe_ker,add_zero]
    · rw [map_add]
      change (D v).2 + (D u.val).2 = w
      change (D u.val).2 = w - (D v).2 at hu
      rw [hu,add_sub_cancel]

end Linear

section Inverse
variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]

local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,F)

/-- The global inverse of a smooth homeomorphism is smooth wherever its
derivative is invertible. The inverse function theorem is applied in the
manifold charts and identifies its local inverse with the given one. -/
theorem contMDiff_symm_of_bijective_mfderiv {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (e : X ≃ₜ Y) (he : ContMDiff IX IY n e)
    (bij : ∀ x, Function.Bijective (mfderiv IX IY e x)) :
    ContMDiff IY IX n e.symm := by
  intro y
  let x := e.symm y
  let a := chartAt E x
  let b := chartAt F y
  let G : E → F := b ∘ e ∘ a.symm
  let H : F → E := a ∘ e.symm ∘ b.symm
  have ax : x ∈ a.source := mem_chart_source E x
  have by' : y ∈ b.source := mem_chart_source F y
  have ex : e x = y := e.apply_symm_apply y
  have hG : G (a x) = b y := by
    change b (e (a.symm (a x))) = b y
    rw [a.left_inv ax,ex]
  have smooth : ContDiffAt ℝ n G (a x) := by
    have h := ((contMDiffAt_iff.mp (he x)).2)
    apply contDiffWithinAt_univ.mp
    simpa [a,b,G,ex,mfld_simps] using h
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E →L[ℝ] F := mfderiv IX IY e x
  let U : E ≃L[ℝ] F := (LinearEquiv.ofBijective L.toLinearMap (bij x)).toContinuousLinearEquiv
  have hU : HasFDerivAt G (U : E →L[ℝ] F) (a x) := by
    have h := ((he x).mdifferentiableAt (ne_of_gt (zero_lt_one.trans_le hn))).hasMFDerivAt.2
    simpa [a,b,G,ex,U,L,mfld_simps] using! h
  have au : ∀ᶠ z in 𝓝 (a x), z ∈ a.target := a.open_target.mem_nhds (a.map_source ax)
  have bu : ∀ᶠ z in 𝓝 (a x), e (a.symm z) ∈ b.source := by
    have c := e.continuous.continuousAt.comp (a.symm.continuousAt (a.map_source ax))
    have eq : e (a.symm (a x)) = y := by rw [a.left_inv ax,ex]
    have s : b.source ∈ 𝓝 ((e ∘ a.symm) (a x)) := by
      change b.source ∈ 𝓝 (e (a.symm (a x)))
      rw [eq]
      exact b.open_source.mem_nhds by'
    exact c s
  have hInv : ∀ᶠ z in 𝓝 (a x), H (G z) = z := by
    filter_upwards [au,bu] with z hz hzb
    change a (e.symm (b.symm (b (e (a.symm z))))) = z
    rw [b.left_inv hzb,e.symm_apply_apply,a.right_inv hz]
  have eq := (smooth.hasStrictFDerivAt' hU (ne_of_gt (zero_lt_one.trans_le hn))).localInverse_unique hInv
  have hs : ContDiffAt ℝ n H (b y) := hG ▸ (smooth.to_localInverse hU (ne_of_gt (zero_lt_one.trans_le hn))).congr_of_eventuallyEq eq
  apply contMDiffAt_iff.mpr
  exact ⟨e.symm.continuous.continuousAt,by
    simpa [a,b,x,H,mfld_simps] using hs.contDiffWithinAt (s := range IY)⟩

theorem smooth_symm_of_bijective_mfderiv (e : X ≃ₜ Y) (he : ContMDiff IX IY ∞ e)
    (bij : ∀ x, Function.Bijective (mfderiv IX IY e x)) :
    ContMDiff IY IX ∞ e.symm :=
  contMDiff_symm_of_bijective_mfderiv (by simp) e he bij

end Inverse

section Bundle
variable {E B V X S W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace W] [ChartedSpace V W]

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IF" => 𝓘(ℝ,V)
local notation "IP" => ModelWithCorners.prod IB IF

/-- A real-smooth comparison over the base whose fiber differential is
invertible has a real-smooth inverse. The given homeomorphism and
smoothness are the moduli-space inputs to Lemma 6.31. -/
def bundleComparison {n : WithTop ℕ∞} (hn : 1 ≤ n) (f : X → S) (F : X ≃ₜ S × W)
    (over : ∀ x, (F x).1 = f x)
    (smooth : ContMDiff IX IP n F)
    (onto : ∀ x, Function.Surjective (mfderiv IX IB f x))
    (fiber : ∀ x, Function.Bijective (fun v : LinearMap.ker (mfderiv IX IB f x).toLinearMap =>
      (mfderiv IX IP F x v.val).2)) : Diffeomorph IX IP X (S × W) n where
  toEquiv := F.toEquiv
  contMDiff_toFun := smooth
  contMDiff_invFun := by
    have bij (x : X) : Function.Bijective (mfderiv IX IP F x) := by
      have over' : (Prod.fst ∘ F : X → S) = f := funext over
      have h : mfderiv IX IB (Prod.fst ∘ F) x = mfderiv IX IB f x := by
        rw [over']
      rw [mfderiv_comp x mdifferentiableAt_fst ((smooth x).mdifferentiableAt (ne_of_gt (zero_lt_one.trans_le hn))),mfderiv_fst] at h
      exact bijective_of_vertical_bijective (mfderiv IX IB f x).toLinearMap
        (mfderiv IX IP F x).toLinearMap (fun v => congrArg (fun L : E →L[ℝ] B => L v) h)
        (onto x) (fiber x)
    letI : ChartedSpace (B × V) (S × W) :=
      inferInstanceAs (ChartedSpace (ModelProd B V) (S × W))
    rw [← modelWithCornersSelf_prod]
    rw [← modelWithCornersSelf_prod] at smooth bij
    exact contMDiff_symm_of_bijective_mfderiv hn F smooth bij

/-- The smooth bundle isomorphism of Lemma 6.31. -/
def smoothBundleComparison (f : X → S) (F : X ≃ₜ S × W)
    (over : ∀ x, (F x).1 = f x)
    (smooth : ContMDiff IX IP ∞ F)
    (onto : ∀ x, Function.Surjective (mfderiv IX IB f x))
    (fiber : ∀ x, Function.Bijective (fun v : LinearMap.ker (mfderiv IX IB f x).toLinearMap =>
      (mfderiv IX IP F x v.val).2)) : Diffeomorph IX IP X (S × W) ∞ :=
  bundleComparison (by simp) f F over smooth onto fiber

/-- A real-analytic comparison with invertible fiber derivatives has
a real-analytic inverse over the base. -/
def analyticBundleComparison (f : X → S) (F : X ≃ₜ S × W)
    (over : ∀ x, (F x).1 = f x)
    (analytic : ContMDiff IX IP ω F)
    (onto : ∀ x, Function.Surjective (mfderiv IX IB f x))
    (fiber : ∀ x, Function.Bijective (fun v : LinearMap.ker (mfderiv IX IB f x).toLinearMap =>
      (mfderiv IX IP F x v.val).2)) : Diffeomorph IX IP X (S × W) ω :=
  bundleComparison (by simp) f F over analytic onto fiber

end Bundle
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
