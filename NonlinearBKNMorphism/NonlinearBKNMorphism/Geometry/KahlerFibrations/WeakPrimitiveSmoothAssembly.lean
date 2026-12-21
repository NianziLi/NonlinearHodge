import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveProjectedTransport

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y]

variable {c d : Patch n Y} {L K : Set (Coord n)}

open scoped Classical in
def extendCovector (c d : Patch n Y) (b : Coord n → Covector n) (x : Coord n) : Covector n :=
  if c.param x ∈ chartSet d then
    (b (changeParam c d x)).comp (fderiv ℝ (changeParam c d) x) else 0

omit [T2Space Y] in
theorem extend_eval (c d : Patch n Y) (b : Coord n → Covector n) (x v : Coord n) :
    extendCovector c d b x v = onOverlap₁ c d b x v := by
  unfold extendCovector onOverlap₁
  split <;> rfl

omit [T2Space Y] in
private theorem pull_smooth_exterior {g : Coord n → Coord n} {x : Coord n}
    (hg : ContDiffAt ℝ ∞ g x) {b : Coord n → Covector n} (hb : ContDiff ℝ ∞ b) :
    ContDiffAt ℝ ∞ (fun z => (b (g z)).comp (fderiv ℝ g z)) x ∧ ∀ v w,
      localExterior (fun z => (b (g z)).comp (fderiv ℝ g z)) x v w =
      localExterior b (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  refine ⟨(hb.contDiffAt.comp x hg).clm_comp hd, fun v w => ?_⟩
  have h := ((hb.differentiable (by simp) (g x)).hasFDerivAt.comp x
    (hg.differentiableAt (by simp)).hasFDerivAt).clm_comp
      ((hd.differentiableAt (by simp)).hasFDerivAt)
  have H (v w : Coord n) :
      fderiv ℝ (fun z => (b (g z)).comp (fderiv ℝ g z)) x v w =
      b (g x) (fderiv ℝ (fderiv ℝ g) x v w) +
        fderiv ℝ b (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
    change fderiv ℝ (fun z => ((b ∘ g) z).comp (fderiv ℝ g z)) x v w = _
    rw [h.fderiv]
    rfl
  simp only [localExterior,altJet_apply,H]
  rw [hg.isSymmSndFDerivAt (by simp) v w,add_sub_add_left_eq_sub]

theorem extend_smooth_exterior (hc : SmoothPatch c) (hd : SmoothPatch d)
    {b : Coord n → Covector n} (hb : ContDiff ℝ ∞ b)
    (hk : IsCompact K) (hi : K ⊆ d.dom) (hs : tsupport b ⊆ K)
    {x : Coord n} (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (extendCovector c d b) x ∧ ∀ v w,
      localExterior (extendCovector c d b) x v w =
      onOverlap₂ c d (localExterior b) x v w := by
  by_cases hh : c.param x ∈ chartSet d
  · have he : extendCovector c d b =ᶠ[𝓝 x] fun z =>
        (b (changeParam c d z)).comp (fderiv ℝ (changeParam c d) z) := by
      filter_upwards [(c.hol _ hx).continuousAt (d.openImage.mem_nhds hh)] with z hz
      exact ite_eq_left (show c.param z ∈ chartSet d from hz)
    obtain ⟨h₁,h₂⟩ := pull_smooth_exterior
      ((overlap_transition hc hd hx hh).restrict_scalars ℝ) hb
    refine ⟨h₁.congr_of_eventuallyEq he,fun v w => ?_⟩
    unfold localExterior onOverlap₂
    rw [he.fderiv_eq,ite_eq_left hh]
    exact h₂ v w
  · have hK := hk.image_of_continuousOn (f := d.param)
      (fun y hy => (d.hol y (hi hy)).continuousAt.continuousWithinAt)
    have hne : c.param x ∉ d.param '' K := by
      rintro ⟨z,hz,hz'⟩
      exact hh ⟨z,hi hz,hz'⟩
    have he : extendCovector c d b =ᶠ[𝓝 x] fun _ => (0 : Covector n) := by
      filter_upwards [(c.hol _ hx).continuousAt (hK.isClosed.isOpen_compl.mem_nhds hne)]
        with z hz
      unfold extendCovector
      split
      next h =>
        have hn : changeParam c d z ∉ tsupport b := fun h' => hz
          ⟨_,hs h',(readSpec d h).2.1⟩
        rw [image_eq_zero_of_notMem_tsupport hn]
        rfl
      next => rfl
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he,fun v w => ?_⟩
    simp only [localExterior,he.fderiv_eq,fderiv_const_apply,altJet_apply,onOverlap₂,
      ite_eq_right hh,zero_apply,sub_zero]

omit [T2Space Y] in
theorem extend_compatible (hc : SmoothPatch c) (hd : SmoothPatch d)
    {p : Patch n Y} (hp : SmoothPatch p) (b : Coord n → Covector n)
    {x : Coord n} (hx : x ∈ c.dom) (hi : c.param x ∈ chartSet d) (v : Coord n) :
    extendCovector d p b (changeParam c d x) (fderiv ℝ (changeParam c d) x v) =
      extendCovector c p b x v := by
  have he : d.param (changeParam c d x) = c.param x := (readSpec d hi).2.1
  rw [extend_eval,extend_eval]
  unfold onOverlap₁
  rw [he]
  split
  next h =>
    have hcomp : changeParam c p =ᶠ[𝓝 x] changeParam d p ∘ changeParam c d := by
      filter_upwards [(c.hol _ hx).continuousAt (d.openImage.mem_nhds hi)] with z hz
      exact congrArg (reader p) (readSpec d hz).2.1.symm
    have hg := ((overlap_transition hc hd hx hi).restrict_scalars ℝ).differentiableAt
      (by simp)
    have hq := ((overlap_transition hd hp (show changeParam c d x ∈ d.dom from
      (readSpec d hi).1) (he.symm ▸ h)).restrict_scalars ℝ).differentiableAt (by simp)
    rw [hcomp.self_of_nhds,hcomp.fderiv_eq,fderiv_comp x hq hg]
    rfl
  next => rfl

def assemble (A : AtlasPartition n Y) (b : A.points → Coord n → Covector n) :
    OneForm n Y :=
  fun c x => ∑ p : A.points, extendCovector c (A.chart p) (b p) x

omit [T2Space Y] in
theorem assemble_eval (A : AtlasPartition n Y) (b : A.points → Coord n → Covector n)
    (c : Patch n Y) (x v : Coord n) :
    assemble A b c x v = ∑ p, onOverlap₁ c (A.chart p) (b p) x v := by
  simp only [assemble,sum_apply,extend_eval]

/-- A smooth one-form in smooth coordinate patches with pointwise overlap law. -/
def SmoothCovectorField (a : OneForm n Y) : Prop :=
  (∀ c, SmoothPatch c → ∀ x ∈ c.dom, ContDiffAt ℝ ∞ (a c) x) ∧
  ∀ c d, SmoothPatch c → SmoothPatch d → ∀ x ∈ c.dom, c.param x ∈ chartSet d → ∀ v,
    a d (changeParam c d x) (fderiv ℝ (changeParam c d) x v) = a c x v

theorem assemble_smooth_exterior (A : AtlasPartition n Y)
    {b : A.points → Coord n → Covector n}
    {K : A.points → Set (Coord n)} (hk : ∀ p, IsCompact (K p))
    (hi : ∀ p, K p ⊆ (A.chart p).dom)
    (hb : ∀ p, ContDiff ℝ ∞ (b p) ∧ tsupport (b p) ⊆ K p) :
    SmoothCovectorField (assemble A b) ∧ ∀ c, SmoothPatch c → ∀ x ∈ c.dom, ∀ v w,
      localExterior (assemble A b c) x v w =
        ∑ p, onOverlap₂ c (A.chart p) (localExterior (b p)) x v w := by
  have hg (c : Patch n Y) (hc : SmoothPatch c) (x) (hx : x ∈ c.dom) (p : A.points) :=
    extend_smooth_exterior hc (A.smooth_chart p) (hb p).1 (hk p) (hi p) (hb p).2 hx
  refine ⟨⟨fun c hc x hx => ?_,fun c d hc hd x hx h v => ?_⟩,fun c hc x hx v w => ?_⟩
  · exact ContDiffAt.sum (s := Finset.univ) (f := fun p => extendCovector c (A.chart p) (b p))
      (fun p _ => (hg c hc x hx p).1)
  · simp only [assemble,sum_apply]
    exact Finset.sum_congr rfl fun p _ => extend_compatible hc hd (A.smooth_chart p) _ hx h v
  · have hh := fderiv_fun_sum (A := fun p => extendCovector c (A.chart p) (b p))
      (u := Finset.univ) (fun p _ => (hg c hc x hx p).1.differentiableAt (by simp))
    unfold localExterior assemble
    rw [altJet_apply,hh]
    simp only [sum_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => (hg c hc x hx p).2 v w

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
