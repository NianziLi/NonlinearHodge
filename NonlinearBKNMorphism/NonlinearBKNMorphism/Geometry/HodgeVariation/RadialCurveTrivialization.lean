import NonlinearBKNMorphism.Analysis.ODE.SmoothLocalOdeEvolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Tactic.FunProp

/-
Nonlinear harmonic bundles, proof of Theorem 6.32, first local step
(line 2851, also used for Theorem 1.16).

We use projective analytic coordinates. A projective point is represented
by its rank-one Hermitian projector. The induced Euclidean metric gives
the orthogonal horizontal distribution. The additional stationary ODE
variable is the radial velocity. Compactness supplies a common short time
τ and a common velocity neighborhood. Running with velocity b/τ then
lifts the entire segment to b. Reversing the two evaluation times gives
the inverse. The last part transfers the maps to the original fibers.
-/

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace BigOperators

namespace NzLean.VariationNonabelianHodgeStructure
namespace RadialCoordinates

abbrev Plane := ℝ × ℝ
abbrev Times (B : Type*) := ℝ × ℝ × B

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem pairDerivative {u : ℝ → E} {v : ℝ → F}
    {a : E} {b : F} {t : ℝ} (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b t) :
    HasDerivAt (fun r => (u r,v r)) (a,b) t := by
  have h₁ : HasFDerivAt u ((1 : ℝ →L[ℝ] ℝ).smulRight a) t := hu
  have h₂ : HasFDerivAt v ((1 : ℝ →L[ℝ] ℝ).smulRight b) t := hv
  exact h₁.prodMk h₂

private theorem rayDerivative (v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => r • v) v t := by
  exact ((1 : ℝ →L[ℝ] ℝ).smulRight v).hasFDerivAt

private theorem shiftedRayDerivative (x v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  have hx : HasDerivAt (fun _ : ℝ => x) 0 t := hasDerivAt_const _ _
  have h := hx.add (rayDerivative v t)
  rw [zero_add] at h
  exact h

private theorem smoothDifferential {D : Set E} {f : E → F}
    (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) {x : E} (hx : x ∈ D) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x := by
  have h := hf.contDiffAt (ho.mem_nhds hx)
  exact h.fderiv_right (by simp)

private theorem propagate {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {J : Set ℝ} (hJ : IsPreconnected J) (u v : ℝ → Y)
    (hu : ∀ t ∈ J, ContinuousAt u t) (hv : ∀ t ∈ J, ContinuousAt v t)
    (hl : ∀ t ∈ J, u t = v t → u =ᶠ[𝓝 t] v)
    {s : ℝ} (hs : s ∈ J) (he : u s = v s) : EqOn u v J := by
  let A := {t | u t = v t}
  have yes (t : ℝ) (ht : t ∈ J) (h : u t = v t) : t ∈ interior A :=
    mem_interior_iff_mem_nhds.mpr (hl t ht h)
  have no (t : ℝ) (ht : t ∈ J) (h : u t ≠ v t) : t ∈ interior (Aᶜ) := by
    let D : Set (Y × Y) := {p | p.1 = p.2}
    have hd : IsClosed D := isClosed_eq continuous_fst continuous_snd
    have hm : (u t,v t) ∈ Dᶜ := h
    have hc : ContinuousAt (fun r => (u r,v r)) t :=
      (hu t ht).prodMk (hv t ht)
    exact mem_interior_iff_mem_nhds.mpr
      (hc.eventually (hd.isOpen_compl.eventually_mem hm))
  have cover : J ⊆ interior A ∪ interior (Aᶜ) := by
    intro t ht
    by_cases h : u t = v t
    · exact Or.inl (yes t ht h)
    · exact Or.inr (no t ht h)
  intro t ht
  by_contra h
  obtain ⟨r,_,hr,hr'⟩ := hJ _ _ isOpen_interior isOpen_interior cover
    ⟨s,hs,yes s hs he⟩ ⟨t,ht,no t ht h⟩
  exact (interior_subset hr') (interior_subset hr)

variable [FiniteDimensional ℝ E]

/- Restricting the time domain before applying the evolution theorem
allows comparison with solutions defined on arbitrarily small intervals. -/
private theorem sameNear {Ω : Set (ℝ × E)} (ho : IsOpen Ω)
    (V : ℝ × E → E) (hV : ContDiffOn ℝ ∞ V Ω)
    (u v : ℝ → E) {s : ℝ} (he : u s = v s)
    (hu : ∀ᶠ t in 𝓝 s, (t,u t) ∈ Ω ∧ HasDerivAt u (V (t,u t)) t)
    (hv : ∀ᶠ t in 𝓝 s, (t,v t) ∈ Ω ∧ HasDerivAt v (V (t,v t)) t) :
    u =ᶠ[𝓝 s] v := by
  obtain ⟨W,hW,hw,hs⟩ := _root_.mem_nhds_iff.mp (hu.and hv)
  let D := Ω ∩ (W ×ˢ (univ : Set E))
  have hd : IsOpen D := ho.inter (hw.prod isOpen_univ)
  have hi : (s,u s) ∈ D := ⟨(hW hs).1.1,hs,mem_univ _⟩
  have hdV : ContDiffOn ℝ ∞ V D := hV.mono (fun _ h => h.1)
  obtain ⟨a,b,U,G,ht,_,hy,hsub,_,hsol⟩ :=
    NzLean.HolomorphicConnections.smoothLocalOdeEvolution D hd V hdV s (u s) hi
  have inside (t : ℝ) (h : t ∈ Ioo a b) : t ∈ W :=
    (hsub (show (t,u s) ∈ Ioo a b ×ˢ U from ⟨h,hy⟩)).2.1
  have uniq := (hsol s ht (u s) hy).2.2
  have h₁ := uniq u rfl (fun t h =>
    ⟨⟨(hW (inside t h)).1.1,inside t h,mem_univ _⟩,(hW (inside t h)).1.2⟩)
  have h₂ := uniq v he.symm (fun t h =>
    ⟨⟨(hW (inside t h)).2.1,inside t h,mem_univ _⟩,(hW (inside t h)).2.2⟩)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with t h
  exact (h₁ h).trans (h₂ h).symm

private theorem frozen {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J)
    (u : ℝ → E) (hd : ∀ t ∈ J, HasDerivAt u 0 t)
    {s : ℝ} (hs : s ∈ J) : EqOn u (fun _ => u s) J := by
  refine propagate hc u (fun _ => u s) (fun t ht => (hd t ht).continuousAt)
    (fun _ _ => continuousAt_const) ?_ hs rfl
  intro t ht he
  refine sameNear (Ω := univ) isOpen_univ (fun _ => (0 : E))
    contDiff_const.contDiffOn u (fun _ => u s) he ?_ ?_
  · filter_upwards [ho.mem_nhds ht] with r hr
    exact ⟨mem_univ _,hd r hr⟩
  · exact Eventually.of_forall fun r => ⟨mem_univ _,hasDerivAt_const _ _⟩

end Calculus

def axisX : Plane := (1,0)
def axisY : Plane := (0,1)

def jacobian (L : Plane →L[ℝ] Plane) : ℝ :=
  (L axisX).1 * (L axisY).2 - (L axisX).2 * (L axisY).1

def PositiveAt (f : Plane → Plane) (z : Plane) : Prop :=
  ∃ L : Plane →L[ℝ] Plane, HasFDerivAt f L z ∧ 0 < jacobian L

private theorem positiveNear {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : Set (T × Plane)} (ho : IsOpen D) (g : T × Plane → Plane)
    (hg : ContDiffOn ℝ ∞ g D) {p : T} {z : Plane} (h : (p,z) ∈ D)
    (hid : ∀ᶠ v in 𝓝 z, g (p,v) = v) :
    ∀ᶠ q in 𝓝 (p,z), q ∈ D ∧ PositiveAt (fun v => g (q.1,v)) q.2 := by
  let i : Plane →L[ℝ] (T × Plane) :=
    (0 : Plane →L[ℝ] T).prod (ContinuousLinearMap.id ℝ Plane)
  let L (q : T × Plane) := (fderiv ℝ g q).comp i
  have di (v : Plane) : HasFDerivAt (fun y : Plane => y)
      (ContinuousLinearMap.id ℝ Plane) v :=
    (ContinuousLinearMap.id ℝ Plane).hasFDerivAt
  have dl (q : T × Plane) (hq : q ∈ D) :
      HasFDerivAt (fun v => g (q.1,v)) (L q) q.2 := by
    have dc : HasFDerivAt (fun _ : Plane => q.1) (0 : Plane →L[ℝ] T) q.2 :=
      hasFDerivAt_const _ _
    exact ((hg.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp
      q.2 (dc.prodMk (di q.2))
  have hL : L (p,z) = ContinuousLinearMap.id ℝ Plane :=
    (dl _ h).unique ((di z).congr_of_eventuallyEq hid)
  have cl (v : Plane) : ContinuousAt (fun q => L q v) (p,z) :=
    (smoothDifferential ho hg h).continuousAt.clm_apply
      (show ContinuousAt (fun _ : T × Plane => i v) (p,z) from continuousAt_const)
  have cj : ContinuousAt (fun q => jacobian (L q)) (p,z) :=
    ((cl axisX).fst.mul (cl axisY).snd).sub ((cl axisX).snd.mul (cl axisY).fst)
  have hj : jacobian (L (p,z)) ∈ Ioi (0 : ℝ) := by
    rw [hL]
    simp [jacobian,axisX,axisY]
  filter_upwards [ho.mem_nhds h,cj.eventually (isOpen_Ioi.eventually_mem hj)] with q hq hp
  exact ⟨hq,L q,dl q hq,hp⟩

section Horizontal

variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/- Gram-Schmidt on the two vertical coordinate derivatives. -/
private def ratio (u v : H) : ℝ := ⟪u,v⟫_ℝ / ⟪v,v⟫_ℝ

private def secondAxis (D : (B × Plane) →L[ℝ] H) : Plane :=
  axisY - ratio (D (0,axisY)) (D (0,axisX)) • axisX

private def speed (D : (B × Plane) →L[ℝ] H) (w : B) : Plane :=
  -(ratio (D (w,0)) (D (0,axisX)) • axisX +
    ratio (D (w,0)) (D (0,secondAxis D)) • secondAxis D)

private theorem axisX_ne : axisX ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : ℝ) = 0 from congrArg Prod.fst h)

private theorem secondAxis_ne (D : (B × Plane) →L[ℝ] H) : secondAxis D ≠ 0 := by
  intro h
  have he := congrArg Prod.snd h
  simp [secondAxis,axisX,axisY] at he

private theorem inner_ne {x : H} (hx : x ≠ 0) : ⟪x,x⟫_ℝ ≠ 0 := by
  simpa only [Ne,inner_self_eq_zero] using hx

private theorem ratio_mul (u : H) {v : H} (hv : v ≠ 0) :
    ratio u v * ⟪v,v⟫_ℝ = ⟪u,v⟫_ℝ := div_mul_cancel₀ _ (inner_ne hv)

private theorem speed_orthogonal (D : (B × Plane) →L[ℝ] H)
    (hx : D (0,axisX) ≠ 0) (hy : D (0,secondAxis D) ≠ 0)
    (w : B) (z : Plane) : ⟪D (w,speed D w),D (0,z)⟫_ℝ = 0 := by
  let k := ratio (D (0,axisY)) (D (0,axisX))
  have hb : D (0,secondAxis D) = D (0,axisY) - k • D (0,axisX) := by
    rw [← map_smul,← map_sub]
    apply congrArg D
    apply Prod.ext
    · simp
    · rfl
  have hyx : ⟪D (0,secondAxis D),D (0,axisX)⟫_ℝ = 0 := by
    rw [hb,inner_sub_left,real_inner_smul_left]
    exact sub_eq_zero.mpr (ratio_mul (D (0,axisY)) hx).symm
  have hxy : ⟪D (0,axisX),D (0,secondAxis D)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hyx
  have hv : D (w,speed D w) = D (w,0) -
      (ratio (D (w,0)) (D (0,axisX)) • D (0,axisX) +
       ratio (D (w,0)) (D (0,secondAxis D)) • D (0,secondAxis D)) := by
    rw [← map_smul,← map_smul,← map_add,← map_sub]
    apply congrArg D
    apply Prod.ext
    · simp
    · simp [speed]
  have hz : ((0 : B),z) =
      (z.1 + z.2 * k) • ((0 : B),axisX) + z.2 • ((0 : B),secondAxis D) := by
    apply Prod.ext
    · simp
    · change z = (z.1 + z.2 * k) • axisX + z.2 • secondAxis D
      apply Prod.ext <;> simp [secondAxis,axisX,axisY,k]
  rw [hv,hz,map_add,map_smul,map_smul]
  simp only [inner_add_right,inner_smul_right,inner_sub_left,inner_add_left,
    real_inner_smul_left,hyx,hxy,ratio_mul (D (w,0)) hx,ratio_mul (D (w,0)) hy,
    mul_zero,zero_add,add_zero,sub_self]

/- Two horizontal vectors with the same base component differ by a
vertical vector. The squared norm of that difference vanishes. -/
private theorem sameVelocity (D : (B × Plane) →L[ℝ] H)
    (w : B) (z r : Plane) (v : H) (hd : D (w,z) = v)
    (hi : ∀ u : Plane, u ≠ 0 → D (0,u) ≠ 0)
    (hz : ∀ u : Plane, ⟪v,D (0,u)⟫_ℝ = 0)
    (hr : ∀ u : Plane, ⟪D (w,r),D (0,u)⟫_ℝ = 0) : z = r := by
  have he : D (0,z-r) = v - D (w,r) := by
    have e : ((0 : B),z-r) = (w,z) - (w,r) := by
      apply Prod.ext
      · exact (sub_self w).symm
      · rfl
    rw [e,map_sub,hd]
  have hn : ⟪D (0,z-r),D (0,z-r)⟫_ℝ = 0 := by
    calc
      _ = ⟪v - D (w,r),D (0,z-r)⟫_ℝ :=
        congrArg (fun y : H => ⟪y,D (0,z-r)⟫_ℝ) he
      _ = 0 := by
        rw [inner_sub_left]
        exact sub_eq_zero.mpr ((hz (z-r)).trans (hr (z-r)).symm)
  apply sub_eq_zero.mp
  by_contra hne
  exact inner_ne (hi (z-r) hne) hn

private theorem smoothInner {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {u v : T → H} {t : T} (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t) :
    ContDiffAt ℝ ∞ (fun y => ⟪u y,v y⟫_ℝ) t := by
  exact ContDiffAt.inner ℝ hu hv

private theorem smoothRatio {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {u v : T → H} {t : T} (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t)
    (hn : v t ≠ 0) : ContDiffAt ℝ ∞ (fun y => ratio (u y) (v y)) t :=
  (smoothInner hu hv).div (smoothInner hv hv) (inner_ne hn)

private theorem smoothSpeed {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : T → (B × Plane) →L[ℝ] H} {w : T → B} {t : T}
    (hd : ContDiffAt ℝ ∞ D t) (hw : ContDiffAt ℝ ∞ w t)
    (hx : D t (0,axisX) ≠ 0) (hy : D t (0,secondAxis (D t)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => speed (D y) (w y)) t := by
  have h₁ : ContDiffAt ℝ ∞ (fun y => D y (0,axisX)) t :=
    hd.clm_apply contDiffAt_const
  have h₂ : ContDiffAt ℝ ∞ (fun y => D y (0,axisY)) t :=
    hd.clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun y => secondAxis (D y)) t :=
    contDiffAt_const.sub ((smoothRatio h₂ h₁ hx).smul contDiffAt_const)
  have h₃ : ContDiffAt ℝ ∞ (fun y => D y (0,secondAxis (D y))) t :=
    hd.clm_apply (contDiffAt_const.prodMk hs)
  have h₄ : ContDiffAt ℝ ∞ (fun y => D y (w y,0)) t :=
    hd.clm_apply (hw.prodMk contDiffAt_const)
  exact (((smoothRatio h₄ h₁ hx).smul contDiffAt_const).add
    ((smoothRatio h₄ h₃ hy).smul hs)).neg

/- An adapted embedded chart is a graph over an open subset of the
base times a real coordinate plane. Its inverse coordinate is smooth in
the ambient space near the graph. No transport is part of this data. -/
structure Slice (M : Set (B × H)) where
  U : Set (B × Plane)
  op : IsOpen U
  g : B × Plane → H
  k : H → Plane
  cg : ContDiffOn ℝ ∞ g U
  ck : ∀ q ∈ U, ContDiffAt ℝ ∞ k (g q)
  lands : ∀ q ∈ U, (q.1,g q) ∈ M
  left : ∀ q ∈ U, k (g q) = q.2
  around : ∀ q ∈ U, ∀ᶠ y in 𝓝 (q.1,g q), y ∈ M →
    (y.1,k y.2) ∈ U ∧ g (y.1,k y.2) = y.2

variable {M : Set (B × H)}

def Slice.Rep (a : Slice M) (b : B) (x : H) : Prop :=
  (b,a.k x) ∈ a.U ∧ a.g (b,a.k x) = x

def Covers (A : Set (Slice M)) : Prop :=
  ∀ b x, (b,x) ∈ M → ∃ a ∈ A, a.Rep b x

/- The test curves describe the vertical tangent space intrinsically. -/
def Perpendicular (M : Set (B × H)) (b : B) (x v : H) : Prop :=
  ∀ (c : ℝ → H) (d : H), c 0 = x → HasDerivAt c d 0 →
    (∀ᶠ r in 𝓝 (0 : ℝ), (b,c r) ∈ M) → ⟪v,d⟫_ℝ = 0

def Horizontal (M : Set (B × H)) (w : B) (c : ℝ → H) (t : ℝ) : Prop :=
  (t • w,c t) ∈ M ∧ ∃ v, HasDerivAt c v t ∧ Perpendicular M (t • w) (c t) v

def start (p : Times B) : B := p.1 • p.2.2
def finish (p : Times B) : B := p.2.1 • p.2.2

def Travel (M : Set (B × H)) (p : Times B) (x y : H) : Prop :=
  ∃ (J : Set ℝ) (c : ℝ → H), IsOpen J ∧ Convex ℝ J ∧
    p.1 ∈ J ∧ p.2.1 ∈ J ∧ c p.1 = x ∧ c p.2.1 = y ∧
    ∀ t ∈ J, Horizontal M p.2.2 c t

/- Positivity is tested in complex-oriented real coordinates at the
source and target. Below the complex atlas uses real and imaginary parts. -/
def OrientedAt (A : Set (Slice M)) (b b' : B) (x : H) (f : H → H) : Prop :=
  ∃ a ∈ A, a.Rep b x ∧ a.Rep b' (f x) ∧
    PositiveAt (fun z => a.k (f (a.g (b,z)))) (a.k x)

namespace Slice

variable (a : Slice M)

private theorem rep_image {q : B × Plane} (h : q ∈ a.U) :
    a.Rep q.1 (a.g q) := by
  unfold Rep
  rw [a.left q h]
  exact ⟨h,rfl⟩

private theorem near {b : B} {x : H} (h : a.Rep b x) :
    ∀ᶠ y in 𝓝 (b,x), y ∈ M → a.Rep y.1 y.2 := by
  have hn := a.around (b,a.k x) h.1
  rw [h.2] at hn
  exact hn

private theorem ks {b : B} {x : H} (h : a.Rep b x) : ContDiffAt ℝ ∞ a.k x := by
  have hk := a.ck (b,a.k x) h.1
  rwa [h.2] at hk

private theorem gd {q : B × Plane} (h : q ∈ a.U) : DifferentiableAt ℝ a.g q :=
  (a.cg.contDiffAt (a.op.mem_nhds h)).differentiableAt (by simp)

private theorem leftD {q : B × Plane} (h : q ∈ a.U) (z : Plane) :
    fderiv ℝ a.k (a.g q) (fderiv ℝ a.g q (0,z)) = z := by
  have hk := (a.ck q h).differentiableAt (by simp)
  have h₁ := hk.hasFDerivAt.comp q (a.gd h).hasFDerivAt
  have h₂ : HasFDerivAt (a.k ∘ a.g) (ContinuousLinearMap.snd ℝ B Plane) q := by
    apply (ContinuousLinearMap.snd ℝ B Plane).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [a.op.mem_nhds h] with y hy
    exact a.left y hy
  exact congrArg (fun L : (B × Plane) →L[ℝ] Plane => L (0,z)) (h₁.unique h₂)

private theorem nz {q : B × Plane} (h : q ∈ a.U) {z : Plane} (hz : z ≠ 0) :
    fderiv ℝ a.g q (0,z) ≠ 0 := by
  intro he
  have hl := a.leftD h z
  rw [he,map_zero] at hl
  exact hz hl.symm

private theorem orth {q : B × Plane} (h : q ∈ a.U) (w : B) (z : Plane) :
    ⟪fderiv ℝ a.g q (w,speed (fderiv ℝ a.g q) w),fderiv ℝ a.g q (0,z)⟫_ℝ = 0 :=
  speed_orthogonal _ (a.nz h axisX_ne) (a.nz h (secondAxis_ne _)) w z

private theorem velocity {b : ℝ → B} {c : ℝ → H} {t : ℝ} {w : B} {v : H}
    (h : a.Rep (b t) (c t)) (hb : HasDerivAt b w t) (hc : HasDerivAt c v t)
    (hm : ∀ᶠ r in 𝓝 t, (b r,c r) ∈ M) :
    fderiv ℝ a.g (b t,a.k (c t)) (w,fderiv ℝ a.k (c t) v) = v := by
  have hk := ((a.ks h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc
  have hd := (a.gd h.1).hasFDerivAt.comp_hasDerivAt t (pairDerivative hb hk)
  have he : c =ᶠ[𝓝 t] (fun r => a.g (b r,a.k (c r))) := by
    filter_upwards [hm,(hb.continuousAt.prodMk hc.continuousAt).eventually (a.near h)]
      with r hr hr'
    exact (hr' hr).2.symm
  exact (hd.congr_of_eventuallyEq he).unique hc

private theorem normal {q : B × Plane} (h : q ∈ a.U) (w : B) :
    Perpendicular M q.1 (a.g q)
      (fderiv ℝ a.g q (w,speed (fderiv ℝ a.g q) w)) := by
  intro c d hc hd hm
  have hp : a.Rep q.1 (c 0) := by rw [hc]; exact a.rep_image h
  have he := a.velocity (b := fun _ : ℝ => q.1) (c := c) (t := 0)
    hp (hasDerivAt_const _ _) hd hm
  rw [hc,a.left q h] at he
  rw [← he]
  exact a.orth h w _

private theorem test {q : B × Plane} (h : q ∈ a.U) {v : H}
    (hn : Perpendicular M q.1 (a.g q) v) (z : Plane) :
    ⟪v,fderiv ℝ a.g q (0,z)⟫_ℝ = 0 := by
  let p : ℝ → B × Plane := fun r => (q.1,q.2 + r • z)
  have hp : HasDerivAt p (0,z) 0 := by
    exact pairDerivative (hasDerivAt_const _ _) (shiftedRayDerivative q.2 z 0)
  have he : p 0 = q := by simp [p]
  have hm : p 0 ∈ a.U := by rw [he]; exact h
  have hd := (a.gd hm).hasFDerivAt.comp_hasDerivAt 0 hp
  rw [he] at hd
  refine hn (fun r => a.g (p r)) _ (congrArg a.g he) hd ?_
  filter_upwards [hp.continuousAt.eventually (a.op.eventually_mem hm)] with r hr
  exact a.lands (p r) hr

/- The linear uniqueness argument is applied separately from the chain
rule, with the vertical differential of the chart supplying injectivity. -/
private theorem perpendicularVelocity {b : B} {x v : H}
    (hp : a.Rep b x) (w : B) (hn : Perpendicular M b x v)
    (hd : fderiv ℝ a.g (b,a.k x) (w,fderiv ℝ a.k x v) = v) :
    fderiv ℝ a.k x v = speed (fderiv ℝ a.g (b,a.k x)) w := by
  have hn' : Perpendicular M b (a.g (b,a.k x)) v := by
    rw [hp.2]
    exact hn
  exact sameVelocity (fderiv ℝ a.g (b,a.k x)) w (fderiv ℝ a.k x v)
    (speed (fderiv ℝ a.g (b,a.k x)) w) v hd
    (fun u hu => a.nz (q := (b,a.k x)) (z := u) hp.1 hu)
    (a.test hp.1 hn') (a.orth hp.1 w)

private theorem projected {w : B} {c : ℝ → H} {t : ℝ}
    (hp : a.Rep (t • w) (c t)) (h : Horizontal M w c t)
    (hm : ∀ᶠ r in 𝓝 t, (r • w,c r) ∈ M) :
    HasDerivAt (fun r => a.k (c r))
      (speed (fderiv ℝ a.g (t • w,a.k (c t))) w) t := by
  obtain ⟨v,hv,hn⟩ := h.2
  have hd := a.velocity (b := fun r : ℝ => r • w) (c := c)
    (t := t) (w := w) (v := v) hp (rayDerivative w t) hv hm
  have he := a.perpendicularVelocity hp w hn hd
  rw [← he]
  exact ((a.ks hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv

def argument (p : ℝ × B × Plane) : B × Plane := (p.1 • p.2.1,p.2.2)

def omega : Set (ℝ × B × Plane) := argument ⁻¹' a.U

def field (p : ℝ × B × Plane) : B × Plane :=
  (0,speed (fderiv ℝ a.g (argument p)) p.2.1)

private theorem omega_open : IsOpen a.omega :=
  a.op.preimage (show Continuous (argument (B := B)) by unfold argument; fun_prop)

private theorem field_smooth : ContDiffOn ℝ ∞ a.field a.omega := by
  intro p hp
  change argument p ∈ a.U at hp
  let D := fun y : ℝ × B × Plane => fderiv ℝ a.g (argument y)
  have da : ContDiffAt ℝ ∞ argument p := by unfold argument; fun_prop
  have hd : ContDiffAt ℝ ∞ D p := (smoothDifferential a.op a.cg hp).comp p da
  have hs := smoothSpeed (D := D) (w := fun y : ℝ × B × Plane => y.2.1)
    hd (by fun_prop) (a.nz hp axisX_ne) (a.nz hp (secondAxis_ne _))
  exact ((show ContDiffAt ℝ ∞ (fun _ : ℝ × B × Plane => (0 : B)) p from
    contDiffAt_const).prodMk hs).contDiffWithinAt

private theorem coordinates {J : Set ℝ} (ho : IsOpen J) {c : ℝ → H} {w : B}
    (hc : ∀ r ∈ J, Horizontal M w c r) {t : ℝ} (ht : t ∈ J)
    (hp : a.Rep (t • w) (c t)) :
    ∀ᶠ r in 𝓝 t, a.Rep (r • w) (c r) ∧ (r,w,a.k (c r)) ∈ a.omega ∧
      HasDerivAt (fun u => (w,a.k (c u))) (a.field (r,w,a.k (c r))) r := by
  obtain ⟨v,hv,_⟩ := (hc t ht).2
  have hn := ((rayDerivative w t).continuousAt.prodMk hv.continuousAt).eventually (a.near hp)
  filter_upwards [ho.mem_nhds ht,hn] with r hr hr'
  have hh := hr' (hc r hr).1
  have hm : ∀ᶠ u in 𝓝 r, (u • w,c u) ∈ M := by
    filter_upwards [ho.mem_nhds hr] with u hu
    exact (hc u hu).1
  exact ⟨hh,hh.1,pairDerivative (hasDerivAt_const _ _) (a.projected hh (hc r hr) hm)⟩

private theorem pull_smooth {p : Times B} {x : H} (h : a.Rep (start p) x) :
    ContDiffAt ℝ ∞ (fun q : Times B × H => (q.1,a.k q.2)) (p,x) := by
  have h₁ : ContDiffAt ℝ ∞ (fun q : Times B × H => q.1) (p,x) := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun q : Times B × H => q.2) (p,x) := by fun_prop
  exact h₁.prodMk ((a.ks h).comp (p,x) h₂)

end Slice

private theorem travel_reverse {p : Times B} {x y : H} (h : Travel M p x y) :
    Travel M (p.2.1,p.1,p.2.2) y x := by
  obtain ⟨J,c,ho,hc,hs,ht,hx,hy,hh⟩ := h
  exact ⟨J,c,ho,hc,ht,hs,hy,hx,hh⟩

private theorem travel_mem {p : Times B} {x y : H} (h : Travel M p x y) :
    (finish p,y) ∈ M := by
  obtain ⟨J,c,_,_,_,ht,_,hy,hh⟩ := h
  rw [← hy]
  exact (hh _ ht).1

private theorem stationary {p : Times B} (hw : p.2.2 = 0) {x : H}
    (hx : (0,x) ∈ M) : Travel M p x x := by
  refine ⟨univ,fun _ => x,isOpen_univ,convex_univ,mem_univ _,mem_univ _,rfl,rfl,?_⟩
  intro r _
  refine ⟨?_,0,hasDerivAt_const _ _,?_⟩
  · simpa only [hw,smul_zero] using hx
  · intro c d _ _ _
    simp

variable [FiniteDimensional ℝ B]

private theorem travel_unique {A : Set (Slice M)} (ha : Covers A)
    {p : Times B} {x y z : H} (h : Travel M p x y) (h' : Travel M p x z) : y = z := by
  obtain ⟨I,c,oi,ci,si,ti,hc₀,hc₁,hc⟩ := h
  obtain ⟨J,d,oj,cj,sj,tj,hd₀,hd₁,hd⟩ := h'
  have he : EqOn c d (I ∩ J) := by
    refine propagate (ci.inter cj).isPreconnected c d ?_ ?_ ?_ ⟨si,sj⟩
      (hc₀.trans hd₀.symm)
    · intro t ht
      obtain ⟨_,hv,_⟩ := (hc t ht.1).2
      exact hv.continuousAt
    · intro t ht
      obtain ⟨_,hv,_⟩ := (hd t ht.2).2
      exact hv.continuousAt
    · intro t ht e
      obtain ⟨a,_,hx⟩ := ha _ _ (hc t ht.1).1
      have hy : a.Rep (t • p.2.2) (d t) := by rw [← e]; exact hx
      have hu := a.coordinates oi hc ht.1 hx
      have hv := a.coordinates oj hd ht.2 hy
      have hh := sameNear a.omega_open a.field a.field_smooth
        (fun r => (p.2.2,a.k (c r))) (fun r => (p.2.2,a.k (d r))) (s := t)
        (congrArg (fun v => (p.2.2,a.k v)) e)
        (hu.mono (fun _ h => h.2)) (hv.mono (fun _ h => h.2))
      filter_upwards [hu,hv,hh] with r hr hr' ee
      have eq : a.k (c r) = a.k (d r) := congrArg Prod.snd ee
      exact hr.1.2.symm.trans ((congrArg (fun v => a.g (r • p.2.2,v)) eq).trans hr'.1.2)
  exact hc₁.symm.trans ((he ⟨ti,tj⟩).trans hd₁)

def endpoint (M : Set (B × H)) (q : Times B × H) : H :=
  Classical.epsilon fun y => Travel M q.1 q.2 y

private theorem endpoint_eq {A : Set (Slice M)} (ha : Covers A)
    {p : Times B} {x y : H} (h : Travel M p x y) : endpoint M (p,x) = y := by
  have ex : ∃ z, Travel M p x z := ⟨y,h⟩
  exact travel_unique ha (Classical.epsilon_spec ex) h

/- This structure packages the outputs of the local ODE theorem.
Its construction is given immediately below. -/
private structure Window (a : Slice M) where
  l : ℝ
  r : ℝ
  V : Set (B × Plane)
  u : ℝ × ℝ × B × Plane → B × Plane
  zero : (0 : ℝ) ∈ Ioo l r
  op : IsOpen V
  smooth : ContDiffOn ℝ ∞ u (Ioo l r ×ˢ (Ioo l r ×ˢ V))
  diagonal : ∀ s ∈ Ioo l r, ∀ y ∈ V, u (s,s,y) = y
  ode : ∀ s ∈ Ioo l r, ∀ y ∈ V, ∀ t ∈ Ioo l r,
    (t,u (s,t,y)) ∈ a.omega ∧
    HasDerivAt (fun q : ℝ => u (s,q,y)) (a.field (t,u (s,t,y))) t

private theorem window_exists (a : Slice M) (z : Plane) (hz : (0,z) ∈ a.U) :
    ∃ W : Window a, ((0 : B),z) ∈ W.V := by
  have hi : ((0 : ℝ),(0 : B),z) ∈ a.omega := by
    change ((0 : ℝ) • (0 : B),z) ∈ a.U
    simpa using hz
  obtain ⟨l,r,V,u,h₁,h₂,h₃,_,h₄,h₅⟩ :=
    NzLean.HolomorphicConnections.smoothLocalOdeEvolution a.omega a.omega_open
      a.field a.field_smooth 0 (0,z) hi
  exact ⟨⟨l,r,V,u,h₁,h₂,h₄,fun s hs y hy => (h₅ s hs y hy).1,
    fun s hs y hy => (h₅ s hs y hy).2.1⟩,h₃⟩

private def initial (M : Set (B × H)) : Set (Times B × H) :=
  {q | (start q.1,q.2) ∈ M}

private def Good (A : Set (Slice M)) (q : Times B × H) : Prop :=
  q ∈ initial M → Travel M q.1 q.2 (endpoint M q) ∧
    (∃ L : Times B × H → H, ContDiffAt ℝ ∞ L q ∧
      ∀ᶠ u in 𝓝 q, u ∈ initial M → endpoint M u = L u) ∧
    OrientedAt A (start q.1) (finish q.1) q.2 (fun y => endpoint M (q.1,y))

namespace Window

variable {a : Slice M} (W : Window a)

private def pack (q : Times B × Plane) : ℝ × ℝ × B × Plane :=
  (q.1.1,q.1.2.1,q.1.2.2,q.2)

private def dom : Set (Times B × Plane) :=
  pack ⁻¹' (Ioo W.l W.r ×ˢ (Ioo W.l W.r ×ˢ W.V))

private def endZ (q : Times B × Plane) : Plane := (W.u (pack q)).2

omit [FiniteDimensional ℝ B] in
private theorem dom_open : IsOpen W.dom :=
  (isOpen_Ioo.prod (isOpen_Ioo.prod W.op)).preimage
    (show Continuous (pack (B := B)) by unfold pack; fun_prop)

omit [FiniteDimensional ℝ B] in
private theorem endZ_smooth {q : Times B × Plane} (h : q ∈ W.dom) :
    ContDiffAt ℝ ∞ W.endZ q := by
  have h₁ : ContDiffAt ℝ ∞ W.u (pack q) :=
    W.smooth.contDiffAt ((isOpen_Ioo.prod (isOpen_Ioo.prod W.op)).mem_nhds h)
  have h₂ : ContDiffAt ℝ ∞ pack q := by unfold pack; fun_prop
  exact (h₁.comp q h₂).snd

omit [FiniteDimensional ℝ B] in
private theorem positive {z : Plane} (hz : ((0 : B),z) ∈ W.V) :
    ∀ᶠ q in 𝓝 ((0 : Times B),z), q ∈ W.dom ∧
      PositiveAt (fun v => W.endZ (q.1,v)) q.2 := by
  have h : ((0 : Times B),z) ∈ W.dom := ⟨W.zero,W.zero,hz⟩
  refine positiveNear W.dom_open W.endZ
    (fun q hq => (W.endZ_smooth hq).contDiffWithinAt) h ?_
  have hp : ContinuousAt (fun v : Plane => ((0 : B),v)) z := by fun_prop
  filter_upwards [hp.eventually (W.op.eventually_mem hz)] with v hv
  exact congrArg Prod.snd (W.diagonal 0 W.zero (0,v) hv)

private theorem evaluate {p : Times B} {z : Plane} (h : (p,z) ∈ W.dom) :
    (finish p,W.endZ (p,z)) ∈ a.U ∧
    Travel M p (a.g (start p,z)) (a.g (finish p,W.endZ (p,z))) := by
  let y : ℝ → B × Plane := fun t => W.u (p.1,t,p.2.2,z)
  have h₀ : y p.1 = (p.2.2,z) := W.diagonal p.1 h.1 (p.2.2,z) h.2.2
  have dy (t : ℝ) (ht : t ∈ Ioo W.l W.r) : HasDerivAt y (a.field (t,y t)) t :=
    (W.ode p.1 h.1 (p.2.2,z) h.2.2 t ht).2
  have dw (t : ℝ) (ht : t ∈ Ioo W.l W.r) :
      HasDerivAt (fun r => (y r).1) 0 t :=
    (ContinuousLinearMap.fst ℝ B Plane).hasFDerivAt.comp_hasDerivAt t (dy t ht)
  have hf := frozen isOpen_Ioo (convex_Ioo W.l W.r).isPreconnected
    (fun r => (y r).1) dw h.1
  have hw (t : ℝ) (ht : t ∈ Ioo W.l W.r) : (y t).1 = p.2.2 :=
    (hf ht).trans (congrArg Prod.fst h₀)
  have hq (t : ℝ) (ht : t ∈ Ioo W.l W.r) : (t • p.2.2,(y t).2) ∈ a.U := by
    have hm := (W.ode p.1 h.1 (p.2.2,z) h.2.2 t ht).1
    change (t • (y t).1,(y t).2) ∈ a.U at hm
    rwa [hw t ht] at hm
  let c := fun t : ℝ => a.g (t • p.2.2,(y t).2)
  refine ⟨hq _ h.2.1,Ioo W.l W.r,c,isOpen_Ioo,convex_Ioo _ _,h.1,h.2.1,?_,rfl,?_⟩
  · change a.g (p.1 • p.2.2,(y p.1).2) = a.g (p.1 • p.2.2,z)
    rw [h₀]
  · intro t ht
    have dz : HasDerivAt (fun r => (y r).2)
        (speed (fderiv ℝ a.g (t • (y t).1,(y t).2)) (y t).1) t :=
      (ContinuousLinearMap.snd ℝ B Plane).hasFDerivAt.comp_hasDerivAt t (dy t ht)
    rw [hw t ht] at dz
    exact ⟨a.lands _ (hq t ht),_,
      (a.gd (hq t ht)).hasFDerivAt.comp_hasDerivAt t
        (pairDerivative (rayDerivative p.2.2 t) dz),a.normal (hq t ht) p.2.2⟩

private theorem fromPoint {p : Times B} {x : H} (hx : a.Rep (start p) x)
    (h : (p,a.k x) ∈ W.dom) :
    Travel M p x (a.g (finish p,W.endZ (p,a.k x))) := by
  have hh := (W.evaluate (p := p) (z := a.k x) h).2
  rw [hx.2] at hh
  exact hh

private theorem good {A : Set (Slice M)} (hc : Covers A) (ha : a ∈ A)
    {p : Times B} {x : H} (hx : a.Rep (start p) x)
    (h : (p,a.k x) ∈ W.dom)
    (hp : PositiveAt (fun v => W.endZ (p,v)) (a.k x)) : Good A (p,x) := by
  intro _
  let L : Times B × H → H := fun q => a.g (finish q.1,W.endZ (q.1,a.k q.2))
  have dk := a.pull_smooth hx
  have db : ContDiffAt ℝ ∞ (fun q : Times B × H => finish q.1) (p,x) := by
    unfold finish
    fun_prop
  have dz := (W.endZ_smooth h).comp (p,x) dk
  have darg := db.prodMk dz
  have dg := a.cg.contDiffAt (a.op.mem_nhds (W.evaluate h).1)
  have dcomp := dg.comp (p,x) darg
  have dL : ContDiffAt ℝ ∞ L (p,x) := dcomp
  have ht : Travel M p x (L (p,x)) := W.fromPoint hx h
  have ee : endpoint M (p,x) = L (p,x) := endpoint_eq hc ht
  refine ⟨?_,⟨L,dL,?_⟩,a,ha,hx,?_,?_⟩
  · rw [ee]
    exact ht
  · have dc : ContinuousAt (fun q : Times B × H => (start q.1,q.2)) (p,x) := by
      unfold start
      fun_prop
    filter_upwards [dc.eventually (a.near hx),
      dk.continuousAt.eventually (W.dom_open.eventually_mem h)] with q hq hq'
    intro hm
    exact endpoint_eq hc (W.fromPoint (hq hm) hq')
  · change a.Rep (finish p) (endpoint M (p,x))
    rw [ee]
    exact a.rep_image (W.evaluate h).1
  · obtain ⟨D,hD,hpos⟩ := hp
    refine ⟨D,hD.congr_of_eventuallyEq ?_,hpos⟩
    have hv : ContinuousAt (fun v : Plane => (p,v)) (a.k x) := by fun_prop
    filter_upwards [hv.eventually (W.dom_open.eventually_mem h)] with z hz
    have hh := W.evaluate (p := p) (z := z) hz
    change a.k (endpoint M (p,a.g (start p,z))) = W.endZ (p,z)
    rw [endpoint_eq hc hh.2]
    exact a.left _ hh.1

end Window

/- Properness is used in its local compact form. The closed graph lies
in the base times a fixed compact projective ambient space. Points of
that compact space outside the central fiber have a neighborhood disjoint
from the graph. The tube lemma therefore makes both time directions uniform. -/
private theorem good_near {A : Set (Slice M)} (hc : Covers A)
    (hclosed : ∀ x : H, (0,x) ∉ M → ∀ᶠ q in 𝓝 ((0 : B),x), q ∉ M) (x : H) :
    ∀ᶠ q in 𝓝 ((0 : Times B),x), Good A q := by
  have hz : start (0 : Times B) = (0 : B) := zero_smul ℝ _
  have db : ContinuousAt (fun q : Times B × H => (start q.1,q.2)) (0,x) := by
    unfold start
    fun_prop
  by_cases hx : ((0 : B),x) ∈ M
  · obtain ⟨a,ha,h⟩ := hc _ _ hx
    obtain ⟨W,hw⟩ := window_exists a (a.k x) h.1
    have hp : a.Rep (start (0 : Times B)) x := by rw [hz]; exact h
    filter_upwards [db.eventually (a.near hp),
      (a.pull_smooth hp).continuousAt.eventually (W.positive hw)] with q hq hq'
    intro hm
    exact W.good hc ha (hq hm) hq'.1 hq'.2 hm
  · have hn : ∀ᶠ q in 𝓝 (start (0 : Times B),x), q ∉ M := by
      rw [hz]
      exact hclosed x hx
    filter_upwards [db.eventually hn] with q hq
    intro hm
    exact (hq hm).elim

private theorem uniform {A : Set (Slice M)} (hc : Covers A)
    (hclosed : ∀ x : H, (0,x) ∉ M → ∀ᶠ q in 𝓝 ((0 : B),x), q ∉ M)
    {K : Set H} (hK : IsCompact K) :
    ∀ᶠ p in 𝓝 (0 : Times B), ∀ x ∈ K, Good A (p,x) := by
  let U := interior {q | Good A q}
  have hsub : ({0} : Set (Times B)) ×ˢ K ⊆ U := by
    rintro ⟨p,x⟩ ⟨hp,_⟩
    have he : p = (0 : Times B) := hp
    subst p
    exact mem_interior_iff_mem_nhds.mpr (good_near hc hclosed x)
  obtain ⟨V,W,hv,_,h₀,hw,hh⟩ := generalized_tube_lemma
    isCompact_singleton hK (show IsOpen U from isOpen_interior) hsub
  have hm : (0 : Times B) ∈ V := h₀ rfl
  filter_upwards [hv.mem_nhds hm] with p hp
  intro x hx
  exact interior_subset (hh (show (p,x) ∈ V ×ˢ W from ⟨hp,hw hx⟩))

omit [FiniteDimensional ℝ B] in
private theorem smallTimes {A : Set (Slice M)} {K : Set H} {O : Set B}
    (ho : IsOpen O) (h₀ : (0 : B) ∈ O)
    (hu : ∀ᶠ p in 𝓝 (0 : Times B), ∀ x ∈ K, Good A (p,x)) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : B) r ⊆ O ∧
      ∀ b ∈ Metric.ball (0 : B) r, ∀ x ∈ K,
        Good A ((0,τ,τ⁻¹ • b),x) ∧ Good A ((τ,0,τ⁻¹ • b),x) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨τ,ht,ht'⟩ := exists_between hδ
  let f : B → Times B := fun b => (0,τ,τ⁻¹ • b)
  let g : B → Times B := fun b => (τ,0,τ⁻¹ • b)
  have hf : f 0 ∈ Metric.ball (0 : Times B) δ := by
    change max (dist (0 : ℝ) 0) (max (dist τ 0) (dist (τ⁻¹ • (0 : B)) 0)) < δ
    exact max_lt_iff.mpr ⟨by simpa using hδ,max_lt_iff.mpr
      ⟨by simpa [Real.dist_eq,abs_of_pos ht] using ht',by simpa using hδ⟩⟩
  have hg : g 0 ∈ Metric.ball (0 : Times B) δ := by
    change max (dist τ 0) (max (dist (0 : ℝ) 0) (dist (τ⁻¹ • (0 : B)) 0)) < δ
    exact max_lt_iff.mpr ⟨by simpa [Real.dist_eq,abs_of_pos ht] using ht',
      max_lt_iff.mpr ⟨by simpa using hδ,by simpa using hδ⟩⟩
  have cf : ContinuousAt f 0 := by unfold f; fun_prop
  have cg : ContinuousAt g 0 := by unfold g; fun_prop
  have hn := (ho.eventually_mem h₀).and
    ((cf.eventually (Metric.isOpen_ball.eventually_mem hf)).and
      (cg.eventually (Metric.isOpen_ball.eventually_mem hg)))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨τ,ht,r,hr,fun _ h => (hs h).1,?_⟩
  intro b hb x hx
  exact ⟨hd (hs hb).2.1 x hx,hd (hs hb).2.2 x hx⟩

omit [FiniteDimensional ℝ B] in
private theorem evaluateFamily {A : Set (Slice M)} (p : B → Times B)
    (dp : ContDiff ℝ ∞ p) (i j : B → B)
    (hi : ∀ b, start (p b) = i b) (hj : ∀ b, finish (p b) = j b)
    {b : B} {x : H} (hx : (i b,x) ∈ M) (h : Good A (p b,x)) :
    Travel M (p b) x (endpoint M (p b,x)) ∧
    ContDiffWithinAt ℝ ∞ (fun q : B × H => endpoint M (p q.1,q.2))
      {q | (i q.1,q.2) ∈ M} (b,x) ∧
    OrientedAt A (i b) (j b) x (fun y => endpoint M (p b,y)) := by
  have hm : (p b,x) ∈ initial M := by
    change (start (p b),x) ∈ M
    rwa [hi]
  obtain ⟨ht,⟨L,dL,hL⟩,hor⟩ := h hm
  change OrientedAt A (start (p b)) (finish (p b)) x
    (fun y => endpoint M (p b,y)) at hor
  rw [hi,hj] at hor
  refine ⟨ht,?_,hor⟩
  have ds : ContDiffAt ℝ ∞ (fun q : B × H => (p q.1,q.2)) (b,x) := by
    fun_prop
  have he : ∀ᶠ q in 𝓝 (b,x), (i q.1,q.2) ∈ M →
      endpoint M (p q.1,q.2) = L (p q.1,q.2) := by
    filter_upwards [ds.continuousAt.eventually hL] with q hq
    intro hq'
    apply hq
    change (start (p q.1),q.2) ∈ M
    rwa [hi]
  exact (dL.comp (b,x) ds).contDiffWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_iff.mpr he) (he.self_of_nhds hx)

/- Smoothness is joint in the base and fiber coordinates. The ambient
maps are restricted to the indicated embedded submanifolds. In an adapted
source chart one inserts its graph map, and in a target chart one applies
its inverse coordinate. The base component of both maps is the identity. -/
structure ProductChart (A : Set (Slice M)) (r : ℝ) where
  F : B × H → H
  G : B × H → H
  forward : ∀ b ∈ Metric.ball (0 : B) r, ∀ x, (0,x) ∈ M → (b,F (b,x)) ∈ M
  backward : ∀ b ∈ Metric.ball (0 : B) r, ∀ y, (b,y) ∈ M → (0,G (b,y)) ∈ M
  left : ∀ b ∈ Metric.ball (0 : B) r, ∀ x, (0,x) ∈ M → G (b,F (b,x)) = x
  right : ∀ b ∈ Metric.ball (0 : B) r, ∀ y, (b,y) ∈ M → F (b,G (b,y)) = y
  smooth : ContDiffOn ℝ ∞ F {q | q.1 ∈ Metric.ball (0 : B) r ∧ (0,q.2) ∈ M}
  inverseSmooth : ContDiffOn ℝ ∞ G {q | q.1 ∈ Metric.ball (0 : B) r ∧ q ∈ M}
  fixed : ∀ x, (0,x) ∈ M → F (0,x) = x
  positive : ∀ b ∈ Metric.ball (0 : B) r, ∀ x, (0,x) ∈ M →
    OrientedAt A 0 b x (fun y => F (b,y))
  radial : ∃ τ : ℝ, 0 < τ ∧ ∀ b ∈ Metric.ball (0 : B) r, ∀ x, (0,x) ∈ M →
    Travel M (0,τ,τ⁻¹ • b) x (F (b,x))

private theorem radialProduct {A : Set (Slice M)} (hc : Covers A)
    {O : Set B} (ho : IsOpen O) (h₀ : (0 : B) ∈ O)
    {K : Set H} (hK : IsCompact K) (hk : ∀ b x, (b,x) ∈ M → x ∈ K)
    (hclosed : ∀ x : H, (0,x) ∉ M → ∀ᶠ q in 𝓝 ((0 : B),x), q ∉ M) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : B) r ⊆ O ∧ Nonempty (ProductChart A r) := by
  obtain ⟨τ,hτ,r,hr,hsub,hu⟩ := smallTimes ho h₀ (uniform hc hclosed hK)
  let p : B → Times B := fun b => (0,τ,τ⁻¹ • b)
  let q : B → Times B := fun b => (τ,0,τ⁻¹ • b)
  let F : B × H → H := fun y => endpoint M (p y.1,y.2)
  let G : B × H → H := fun y => endpoint M (q y.1,y.2)
  have dp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have dq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  have hs (b : B) : start (p b) = 0 := zero_smul ℝ _
  have he (b : B) : finish (p b) = b := by
    change τ • τ⁻¹ • b = b
    rw [smul_smul,mul_inv_cancel₀ hτ.ne',one_smul]
  have up (b : B) (hb : b ∈ Metric.ball (0 : B) r) (x : H) (hx : (0,x) ∈ M) :=
    evaluateFamily p dp (fun _ => 0) (fun u => u) hs he
      (b := b) (x := x) hx (hu b hb x (hk _ _ hx)).1
  have down (b : B) (hb : b ∈ Metric.ball (0 : B) r) (y : H) (hy : (b,y) ∈ M) :=
    evaluateFamily q dq (fun u => u) (fun _ => 0) he hs
      (b := b) (x := y) hy (hu b hb y (hk _ _ hy)).2
  have out (b : B) (hb : b ∈ Metric.ball (0 : B) r) (x : H) (hx : (0,x) ∈ M) :
      (b,F (b,x)) ∈ M := by
    have h := travel_mem (up b hb x hx).1
    rw [he] at h
    exact h
  have back (b : B) (hb : b ∈ Metric.ball (0 : B) r) (y : H) (hy : (b,y) ∈ M) :
      (0,G (b,y)) ∈ M := by
    have h := travel_mem (down b hb y hy).1
    have hq : finish (q b) = 0 := hs b
    rw [hq] at h
    exact h
  refine ⟨r,hr,hsub,⟨⟨F,G,out,back,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro b hb x hx
    exact endpoint_eq hc (travel_reverse (up b hb x hx).1)
  · intro b hb y hy
    exact endpoint_eq hc (travel_reverse (down b hb y hy).1)
  · intro y hy
    exact (up y.1 hy.1 y.2 hy.2).2.1.mono (fun _ h => h.2)
  · intro y hy
    exact (down y.1 hy.1 y.2 hy.2).2.1.mono (fun _ h => h.2)
  · intro x hx
    have hw : (p 0).2.2 = 0 := smul_zero _
    exact endpoint_eq hc (stationary hw hx)
  · intro b hb x hx
    exact (up b hb x hx).2.2
  · exact ⟨τ,hτ,fun b hb x hx => (up b hb x hx).1⟩

end Horizontal

/- Analytic coordinates for smooth projective curves. Hermitian projectors
are stored in real Euclidean space, with a real and an imaginary entry for
each matrix position. An affine projective coordinate is a ratio of entries
in one nonzero column. The adapted graph charts use such a coordinate as
their complex fiber variable. -/

abbrev Base (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev Mat (n : ℕ) := EuclideanSpace ℝ (Fin (n+1) × Fin (n+1) × Bool)

def entry {n : ℕ} (p : Mat n) (i j : Fin (n+1)) : ℂ :=
  Complex.mk (p (i,j,false)) (p (i,j,true))

def ProjectivePoint {n : ℕ} (p : Mat n) : Prop :=
  ‖p‖ = 1 ∧ ∃ z : Fin (n+1) → ℂ, ∀ i j, entry p i j = z i * star (z j)

def realCoordinates {d : ℕ} (p : Base d × ℂ) : Base d × Plane :=
  (p.1,p.2.re,p.2.im)

def ComplexSlice {d n : ℕ} {M : Set (Base d × Mat n)} (a : Slice M) : Prop :=
  ∃ i j : Fin (n+1),
    (∀ q ∈ a.U, entry (a.g q) j j ≠ 0 ∧
      entry (a.g q) i j / entry (a.g q) j j = Complex.mk q.2.1 q.2.2) ∧
    ∀ k : Fin (n+1), DifferentiableOn ℂ
      (fun w : Base d × ℂ => entry (a.g (realCoordinates w)) k j /
        entry (a.g (realCoordinates w)) j j)
      {w | realCoordinates w ∈ a.U}

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

abbrev CurveFiber (f : X → S) (s : S) := {x : X // f x = s}

def locus {d n : ℕ} (f : X → S) (e : OpenPartialHomeomorph S (Base d))
    (j : X → Mat n) : Set (Base d × Mat n) :=
  {q | ∃ x, f x ∈ e.source ∧ e (f x) = q.1 ∧ j x = q.2}

/- The local closed-embedding definition of a smooth projective curve
family in analytic coordinates. The adapted charts express the submersion
condition pointwise. Their domains need not contain a whole fiber.
The inverse of the embedding is only required on its image. -/
structure Presentation (f : X → S) (s : S) (d n : ℕ) where
  e : OpenPartialHomeomorph S (Base d)
  mem : s ∈ e.source
  center : e s = 0
  j : X → Mat n
  decode : Base d × Mat n → X
  continuous_j : ContinuousOn j (f ⁻¹' e.source)
  continuous_decode : ContinuousOn decode (locus f e j)
  recover : ∀ x, f x ∈ e.source → decode (e (f x),j x) = x
  projective : ∀ x, f x ∈ e.source → ProjectivePoint (j x)
  closed : IsClosed {q : Base d × Mat n | q.1 ∈ e.target → q ∈ locus f e j}
  charts : Set (Slice (locus f e j))
  cover : Covers charts
  holomorphic : ∀ a ∈ charts, ComplexSlice a

namespace Presentation

variable {f : X → S} {s t : S} {d n d' n' : ℕ}

def point (P : Presentation f s d n) (a : Slice (locus f P.e P.j))
    (w : Base d × ℂ) : X := P.decode (w.1,a.g (realCoordinates w))

def coordinates (P : Presentation f s d n) (a : Slice (locus f P.e P.j))
    (x : X) : Base d × ℂ :=
  (P.e (f x),Complex.mk (a.k (P.j x)).1 (a.k (P.j x)).2)

def Compatible (P : Presentation f s d n) (Q : Presentation f t d' n') : Prop :=
  DifferentiableOn ℂ (fun b => Q.e (P.e.symm b))
    {b | b ∈ P.e.target ∧ P.e.symm b ∈ Q.e.source} ∧
  ∀ a ∈ P.charts, ∀ b ∈ Q.charts,
    DifferentiableOn ℂ (fun w => Q.coordinates b (P.point a w))
      {w | realCoordinates w ∈ a.U ∧ f (P.point a w) ∈ Q.e.source ∧
        b.Rep (Q.e (f (P.point a w))) (Q.j (P.point a w))}

end Presentation

structure SmoothProjectiveCurves (f : X → S) where
  continuous : Continuous f
  baseDimension : S → ℕ
  projectiveDimension : S → ℕ
  localChart : ∀ s, Presentation f s (baseDimension s) (projectiveDimension s)
  compatible : ∀ s t, (localChart s).Compatible (localChart t)

/- For a connected compact oriented surface, genus g means that the
real character space of its fundamental group has dimension 2g. The
periods below are defined directly on loops modulo endpoint homotopy. -/
def Period {Y : Type*} [TopologicalSpace Y] (y : Y) (χ : Path y y → ℝ) : Prop :=
  (∀ p q : Path y y, Path.Homotopic p q → χ p = χ q) ∧
  ∀ p q : Path y y, χ (p.trans q) = χ p + χ q

def HasGenus (Y : Type*) [TopologicalSpace Y] (g : ℕ) : Prop :=
  ConnectedSpace Y ∧ ∀ y : Y, ∃ v : Fin (2*g) → Path y y → ℝ,
    (∀ i, Period y (v i)) ∧ ∀ χ : Path y y → ℝ, Period y χ →
      ∃! c : Fin (2*g) → ℝ, ∀ p, χ p = ∑ i, c i * v i p

namespace Presentation

variable {f : X → S} {s : S} {d n : ℕ} (P : Presentation f s d n)

def neighborhood (r : ℝ) : Set S :=
  P.e.source ∩ P.e ⁻¹' Metric.ball (0 : Base d) r

private theorem open_neighborhood (r : ℝ) : IsOpen (P.neighborhood r) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro u hu
  have hb : P.e u ∈ Metric.ball (0 : Base d) r := hu.2
  exact inter_mem (P.e.open_source.mem_nhds hu.1)
    ((P.e.continuousAt hu.1).eventually (Metric.isOpen_ball.eventually_mem hb))

private theorem mem_iff (u : S) (hu : u ∈ P.e.source) (v : Mat n) :
    (P.e u,v) ∈ locus f P.e P.j ↔ ∃ x, f x = u ∧ P.j x = v := by
  constructor
  · rintro ⟨x,hx,he,hj⟩
    change P.e (f x) = P.e u at he
    have h := congrArg P.e.symm he
    rw [P.e.left_inv hx,P.e.left_inv hu] at h
    exact ⟨x,h,hj⟩
  · rintro ⟨x,hx,hj⟩
    exact ⟨x,by simpa only [hx] using hu,congrArg P.e hx,hj⟩

private theorem separate {x y : X} (hx : f x ∈ P.e.source)
    (he : f x = f y) (hj : P.j x = P.j y) : x = y := by
  have hy : f y ∈ P.e.source := by rw [← he]; exact hx
  calc
    x = P.decode (P.e (f x),P.j x) := (P.recover x hx).symm
    _ = P.decode (P.e (f y),P.j y) := by rw [he,hj]
    _ = y := P.recover y hy

private theorem chart_exists :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Base d) r ⊆ P.e.target ∧
      Nonempty (ProductChart P.charts r) := by
  have h₀ : (0 : Base d) ∈ P.e.target := by
    rw [← P.center]
    exact P.e.map_source P.mem
  have hk : ∀ b x, (b,x) ∈ locus f P.e P.j → x ∈ Metric.sphere (0 : Mat n) 1 := by
    rintro b x ⟨y,hy,_,hj⟩
    change P.j y = x at hj
    rw [Metric.mem_sphere,dist_zero_right,← hj]
    exact (P.projective y hy).1
  have hc : ∀ x : Mat n, (0,x) ∉ locus f P.e P.j →
      ∀ᶠ q in 𝓝 ((0 : Base d),x), q ∉ locus f P.e P.j := by
    intro x hx
    have hn : ((0 : Base d),x) ∈
        {q : Base d × Mat n | q.1 ∈ P.e.target → q ∈ locus f P.e P.j}ᶜ :=
      fun h => hx (h h₀)
    filter_upwards [P.closed.isOpen_compl.eventually_mem hn] with q hq
    intro hm
    exact hq (fun _ => hm)
  exact radialProduct P.cover P.e.open_target h₀ (isCompact_sphere (0 : Mat n) 1) hk hc

/- The equivalence and its inverse are expressed by the jointly smooth
ambient maps in ProductChart. The base coordinate is unchanged. Thus the
regularity conditions refer to the actual maps of the original fibers
in their embedded analytic coordinates. ProductChart.positive records
the positive determinant in the complex orientation of each fiber. -/
def Realizes {r : ℝ} (hs : s ∈ P.neighborhood r) (T : ProductChart P.charts r)
    (F : (↥(P.neighborhood r) × CurveFiber f s) ≃ {y : X // f y ∈ P.neighborhood r}) : Prop :=
  (∀ p, f (F p).val = p.1.val) ∧
  (∀ x : CurveFiber f s, (F (⟨s,hs⟩,x)).val = x.val) ∧
  (∀ p, P.j (F p).val = T.F (P.e p.1.val,P.j p.2.val)) ∧
  (∀ y, (F.symm y).1.val = f y.val) ∧
  (∀ y, P.j (F.symm y).2.val = T.G (P.e (f y.val),P.j y.val))

private theorem realize {r : ℝ} (hs : s ∈ P.neighborhood r)
    (T : ProductChart P.charts r) :
    ∃ F : (↥(P.neighborhood r) × CurveFiber f s) ≃ {y : X // f y ∈ P.neighborhood r},
      P.Realizes hs T F := by
  let U := P.neighborhood r
  let Y := {y : X // f y ∈ U}
  have hx (x : CurveFiber f s) : (0,P.j x.val) ∈ locus f P.e P.j := by
    rw [← P.center]
    exact (P.mem_iff s P.mem _).mpr ⟨x.val,x.property,rfl⟩
  have hy (y : Y) : (P.e (f y.val),P.j y.val) ∈ locus f P.e P.j :=
    (P.mem_iff _ y.property.1 _).mpr ⟨y.val,rfl,rfl⟩
  have ef (p : ↥U × CurveFiber f s) :
      ∃ y : Y, f y.val = p.1.val ∧ P.j y.val = T.F (P.e p.1.val,P.j p.2.val) := by
    obtain ⟨y,hf,hj⟩ := (P.mem_iff p.1.val p.1.property.1 _).mp
      (T.forward _ p.1.property.2 _ (hx p.2))
    have hm : f y ∈ U := by rw [hf]; exact p.1.property
    exact ⟨⟨y,hm⟩,hf,hj⟩
  let F : ↥U × CurveFiber f s → Y := fun p => Classical.choose (ef p)
  have hf (p : ↥U × CurveFiber f s) :
      f (F p).val = p.1.val ∧ P.j (F p).val = T.F (P.e p.1.val,P.j p.2.val) :=
    Classical.choose_spec (ef p)
  have eg (y : Y) : ∃ x : CurveFiber f s,
      P.j x.val = T.G (P.e (f y.val),P.j y.val) := by
    have hm := T.backward _ y.property.2 _ (hy y)
    have hm' : (P.e s,T.G (P.e (f y.val),P.j y.val)) ∈ locus f P.e P.j := by
      rw [P.center]
      exact hm
    obtain ⟨x,hf',hj⟩ := (P.mem_iff s P.mem _).mp hm'
    exact ⟨⟨x,hf'⟩,hj⟩
  let k : Y → CurveFiber f s := fun y => Classical.choose (eg y)
  have hk (y : Y) : P.j (k y).val = T.G (P.e (f y.val),P.j y.val) :=
    Classical.choose_spec (eg y)
  let G : Y → ↥U × CurveFiber f s := fun y => (⟨f y.val,y.property⟩,k y)
  have left : Function.LeftInverse G F := by
    intro p
    apply Prod.ext
    · exact Subtype.ext (hf p).1
    · apply Subtype.ext
      change (k (F p)).val = p.2.val
      apply P.separate
      · rw [(k (F p)).property]
        exact P.mem
      · exact (k (F p)).property.trans p.2.property.symm
      · rw [hk (F p),(hf p).1,(hf p).2]
        exact T.left _ p.1.property.2 _ (hx p.2)
  have right : Function.RightInverse G F := by
    intro y
    apply Subtype.ext
    apply P.separate
    · rw [(hf (G y)).1]
      exact y.property.1
    · exact (hf (G y)).1
    · rw [(hf (G y)).2]
      change T.F (P.e (f y.val),P.j (k y).val) = P.j y.val
      rw [hk]
      exact T.right _ y.property.2 _ (hy y)
  refine ⟨⟨F,G,left,right⟩,fun p => (hf p).1,?_,fun p => (hf p).2,
    fun _ => rfl,fun y => hk y⟩
  intro x
  let p : ↥U × CurveFiber f s := (⟨s,hs⟩,x)
  change (F p).val = x.val
  apply P.separate
  · rw [(hf p).1]
    exact P.mem
  · exact (hf p).1.trans x.property.symm
  · rw [(hf p).2]
    change T.F (P.e s,P.j x.val) = P.j x.val
    rw [P.center]
    exact T.fixed _ (hx x)

end Presentation
end RadialCoordinates

open RadialCoordinates

/-- The radial smooth marking used in the local proof of Theorem 6.32.
The coordinate ball is centered at the specified point. The equivalence is
over the ball and fixes its central fiber. Its smooth coordinate expressions,
smooth inverse, radial lifts and positive fiber Jacobians are recorded in T.
The construction works independently of the genus bound. -/
theorem smoothRadialCurveTrivialization
    {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    (f : X → S) (family : SmoothProjectiveCurves f)
    (g : ℕ) (_hg : 2 ≤ g) (_genus : ∀ u : S, HasGenus (CurveFiber f u) g)
    (s : S) :
    let P := family.localChart s
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Base (family.baseDimension s)) r ⊆ P.e.target ∧
      IsOpen (P.neighborhood r) ∧ ∃ hs : s ∈ P.neighborhood r,
      ∃ T : ProductChart P.charts r,
      ∃ F : (↥(P.neighborhood r) × CurveFiber f s) ≃ {y : X // f y ∈ P.neighborhood r},
        P.Realizes hs T F := by
  let P := family.localChart s
  obtain ⟨r,hr,hsub,⟨T⟩⟩ := P.chart_exists
  have hs : s ∈ P.neighborhood r := by
    refine ⟨P.mem,?_⟩
    change P.e s ∈ Metric.ball 0 r
    rw [P.center]
    exact Metric.mem_ball_self hr
  exact ⟨r,hr,hsub,P.open_neighborhood r,hs,T,P.realize hs T⟩

end NzLean.VariationNonabelianHodgeStructure

end