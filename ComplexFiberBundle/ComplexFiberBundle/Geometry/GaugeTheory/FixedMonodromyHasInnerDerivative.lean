import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Path
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
Li–Sheng, arXiv 2602.13838v3, §6, line 2761, proof of Proposition
6.25, the fixed-monodromy differentiation step used with CTW25,
Lemma 5.12.

The marking and base frame give the family H of based monodromies.
Isomonodromy gives simultaneous conjugacy at each parameter value.
The proof imposes no smoothness on the choice of conjugators.

For a finite tuple we augment the orbit map by the curve parameter.
If its differential has only vertical kernel vectors, translation of
infinitesimal stabilizers gives a moving kernel of the same dimension.
The inverse function theorem and the mean value theorem then make
time locally constant on fibers. A countable dense family of group
translations and the Baire theorem contradict this conclusion.
Minimal dimension of intersections of homogeneous linear kernels
produces a single solution for all loops.

The calculation takes place in the actual identity chart of the
complex Lie group. Right translation and the adjoint action are
expressed by their respective chart derivatives.
-/

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology ContDiff Manifold

namespace NzLean.VariationNonabelianHodgeStructure.FixedMonodromyHasInnerDerivative

private theorem finitelyDetermined {ι : Type*} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (K : ι → Submodule ℝ E) :
    ∃ s : Finset ι, ∀ x : E, (∀ i ∈ s, x ∈ K i) → ∀ i, x ∈ K i := by
  classical
  let R (s : Finset ι) : Submodule ℝ E := ⨅ i ∈ s, K i
  have mem (s : Finset ι) (x : E) : x ∈ R s ↔ ∀ i ∈ s, x ∈ K i := by
    simp only [R, Submodule.mem_iInf]
  have ex : ∃ d : ℕ, ∃ s : Finset ι, Module.finrank ℝ (R s) = d :=
    ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec ex
  refine ⟨s, ?_⟩
  intro x hx i
  have hle : R (insert i s) ≤ R s := by
    intro v hv
    exact (mem s v).mpr fun j hj =>
      (mem (insert i s) v).mp hv j (Finset.mem_insert.mpr (Or.inr hj))
  have hd : Module.finrank ℝ (R s) ≤ Module.finrank ℝ (R (insert i s)) := by
    rw [hs]
    exact Nat.find_min' ex ⟨insert i s, rfl⟩
  have he : R (insert i s) = R s :=
    Submodule.eq_of_le_of_finrank_le hle hd
  have hx' : x ∈ R (insert i s) := by
    rw [he]
    exact (mem s x).mpr hx
  exact (mem (insert i s) x).mp hx' i (Finset.mem_insert_self i s)

private theorem denseHit {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : Dense s) {x : X} {P : X → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P y) : ∃ y ∈ s, P y := by
  haveI : NeBot (𝓝[s] x) := mem_closure_iff_nhdsWithin_neBot.mp (hs x)
  have h₁ : ∀ᶠ y in 𝓝[s] x, y ∈ s := self_mem_nhdsWithin
  have h₂ : ∀ᶠ y in 𝓝[s] x, P y := mem_nhdsWithin_of_mem_nhds hp
  exact (h₁.and h₂).exists

private theorem throughFirst {A : Type*} {B : Type*} {C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (z : A × B) {h : A → C} (hh : ContinuousAt h z.1) :
    ContinuousAt (fun p : A × B => h p.1) z :=
  hh.tendsto.comp (continuous_fst.tendsto z)

private theorem throughSecond {A : Type*} {B : Type*} {C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (z : A × B) {h : B → C} (hh : ContinuousAt h z.2) :
    ContinuousAt (fun p : A × B => h p.2) z :=
  hh.tendsto.comp (continuous_snd.tendsto z)

section Calculus

variable {E : Type*} {F : Type*} {W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem composeD {f : W → E} {g : E → F} {x : W}
    {A : W →L[ℝ] E} {B : E →L[ℝ] F}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x)) :
    HasFDerivAt (g ∘ f) (B.comp A) x :=
  hg.comp x hf

private theorem composeOne {f : W → E} {g : E → F} {x : W}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g (f x)) :
    ContDiffAt ℝ 1 (g ∘ f) x :=
  hg.comp x hf

private theorem differentiableNear {f : W → F} {x : W}
    (h : ContDiffAt ℝ 1 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y := by
    apply h.eventually <;> simp
  exact hh.mono fun _ hy => hy.differentiableAt one_ne_zero

/-- Split the differential into a kernel coordinate and an image coordinate. -/
private theorem splitDifferential [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ F] (D : W →L[ℝ] F) :
    ∃ (P : W →L[ℝ] D.toLinearMap.ker)
      (L : (D.toLinearMap.ker × F) →L[ℝ] W),
      L.comp (P.prod D) = ContinuousLinearMap.id ℝ W ∧
      ∀ k : D.toLinearMap.ker, L (k,0) = k.val := by
  classical
  let K := D.toLinearMap.ker
  obtain ⟨P,hP⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have hpk (k : K) : P k.val = k :=
    congrArg (fun A : K →ₗ[ℝ] K => A k) hP
  let S := P.prod D.toLinearMap
  have hS : Function.Injective S := by
    intro x y h
    have h₁ : P x = P y := congrArg Prod.fst h
    have h₂ : D x = D y := congrArg Prod.snd h
    have hz : D (x-y) = 0 := by rw [map_sub,h₂,sub_self]
    let k : K := ⟨x-y,hz⟩
    have hk : P (x-y) = k := hpk k
    rw [map_sub,h₁,sub_self] at hk
    exact sub_eq_zero.mp (congrArg (fun z : K => z.val) hk.symm)
  obtain ⟨L,hL⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hS)
  have hl (x : W) : L (P x,D x) = x :=
    congrArg (fun A : W →ₗ[ℝ] W => A x) hL
  refine ⟨⟨P,P.continuous_of_finiteDimensional⟩,
    ⟨L,L.continuous_of_finiteDimensional⟩,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact hl x
  · intro k
    have hz : D k.val = 0 := k.property
    have h := hl k.val
    rw [hpk k,hz] at h
    exact h

/-- The time coordinate of the local inverse has zero derivative in
all original kernel directions. The injection J transports that kernel. -/
private theorem inverseVertical [FiniteDimensional ℝ E]
    {K : Submodule ℝ (ℝ × E)}
    (P : (ℝ × E) →L[ℝ] K) (L : (K × F) →L[ℝ] (ℝ × E))
    (hL : ∀ k : K, L (k,0) = k.val)
    (T R : (ℝ × E) → (ℝ × E)) (p : ℝ × E)
    (D : (ℝ × E) →L[ℝ] F)
    (hT : HasFDerivAt T (L.comp (P.prod D)) p)
    (hRT : ∀ᶠ x in 𝓝 p, R (T x) = x)
    (hR : DifferentiableAt ℝ R (T p))
    (hmov : ∃ J : K →ₗ[ℝ] (ℝ × E), Function.Injective J ∧
      ∀ k, (J k).1 = 0 ∧ D (J k) = 0) :
    DifferentiableAt ℝ (fun y => (R y).1) (T p) ∧
      ∀ k : K, fderiv ℝ (fun y => (R y).1) (T p) k.val = 0 := by
  obtain ⟨J,hJ,hzero⟩ := hmov
  have hid : HasFDerivAt (R ∘ T) (ContinuousLinearMap.id ℝ (ℝ × E)) p := by
    apply (hasFDerivAt_id p).congr_of_eventuallyEq
    filter_upwards [hRT] with x hx
    exact hx
  have he := (composeD hT hR.hasFDerivAt).unique hid
  let M := P.toLinearMap.comp J
  have hret (k : K) : fderiv ℝ R (T p) (M k).val = J k := by
    have h : fderiv ℝ R (T p) (L (P (J k),D (J k))) = J k :=
      congrArg (fun A : (ℝ × E) →L[ℝ] (ℝ × E) => A (J k)) he
    rw [(hzero k).2,hL] at h
    exact h
  have hsur : Function.Surjective M := by
    rw [← LinearMap.injective_iff_surjective]
    intro x y hxy
    apply hJ
    rw [← hret x,← hret y,hxy]
  have hg : HasFDerivAt (fun y => (R y).1)
      ((ContinuousLinearMap.fst ℝ ℝ E).comp (fderiv ℝ R (T p))) (T p) :=
    composeD hR.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
  refine ⟨hg.differentiableAt,?_⟩
  intro k
  obtain ⟨l,hl⟩ := hsur k
  rw [← hl,hg.fderiv]
  change (fderiv ℝ R (T p) (M l).val).1 = 0
  rw [hret l]
  exact (hzero l).1

private theorem equalAlongKernel (g : W → ℝ) (K : Submodule ℝ W)
    {B : Set W} (hB : Convex ℝ B)
    (hd : ∀ x ∈ B, DifferentiableAt ℝ g x ∧
      ∀ k : K, fderiv ℝ g x k.val = 0)
    {x y : W} (hx : x ∈ B) (hy : y ∈ B) (hxy : y-x ∈ K) :
    g x = g y := by
  let c (t : ℝ) := x + t • (y-x)
  let L : ℝ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℝ).smulRight (y-x)
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ B := by
    have e : c t = (1-t) • x + t • y := by
      dsimp only [c]
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [e]
    exact hB hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasFDerivAt (g ∘ c) (0 : ℝ →L[ℝ] ℝ) t := by
    obtain ⟨hg,hk⟩ := hd (c t) (hc t ht)
    have dc : HasFDerivAt c L t := L.hasFDerivAt.const_add x
    have he : (fderiv ℝ g (c t)).comp L = 0 := by
      apply ContinuousLinearMap.ext
      intro r
      exact hk ⟨r • (y-x),K.smul_mem r hxy⟩
    have h := composeD dc hg.hasFDerivAt
    rw [he] at h
    exact h
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (g ∘ c) t‖ ≤ (0 : ℝ) := by
    intro t ht
    simp [(hz t ht).fderiv]
  have hi₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hi₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h : ‖(g ∘ c) 1 - (g ∘ c) 0‖ ≤ (0 : ℝ) * ‖(1 : ℝ)-0‖ := by
    apply (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => (hz t ht).differentiableAt) hb <;> assumption
  rw [zero_mul] at h
  have he : g (c 1) = g (c 0) :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have h₀ : c 0 = x := by simp [c]
  have h₁ : c 1 = y := by
    dsimp only [c]
    rw [one_smul]
    abel
  rw [h₁,h₀] at he
  exact he.symm

/-- The local constant-rank argument applied to the time coordinate
on fibers of the augmented orbit map. -/
private theorem localTime [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : (ℝ × E) → F) (a : ℝ × E) (hf : ContDiffAt ℝ 1 f a)
    (hmov : ∀ᶠ p in 𝓝 a,
      ∃ J : (fderiv ℝ f a).toLinearMap.ker →ₗ[ℝ] (ℝ × E),
        Function.Injective J ∧ ∀ k, (J k).1 = 0 ∧ fderiv ℝ f p (J k) = 0) :
    ∃ U ∈ 𝓝 a, ∀ p ∈ U, ∀ q ∈ U, f p = f q → p.1 = q.1 := by
  classical
  letI : ProperSpace (ℝ × E) := FiniteDimensional.proper ℝ (ℝ × E)
  let K := (fderiv ℝ f a).toLinearMap.ker
  obtain ⟨P,L,hI,hL⟩ := splitDifferential (fderiv ℝ f a)
  let T (p : ℝ × E) := L (P p,f p)
  have dt (p : ℝ × E) (hp : DifferentiableAt ℝ f p) :
      HasFDerivAt T (L.comp (P.prod (fderiv ℝ f p))) p := by
    have dp : HasFDerivAt (fun q => (P q,f q))
        (P.prod (fderiv ℝ f p)) p :=
      P.hasFDerivAt.prodMk hp.hasFDerivAt
    exact composeD dp L.hasFDerivAt
  have dt₀ := dt a (hf.differentiableAt one_ne_zero)
  rw [hI] at dt₀
  let e := ContinuousLinearEquiv.refl ℝ (ℝ × E)
  have de : HasFDerivAt T (e : (ℝ × E) →L[ℝ] (ℝ × E)) a := dt₀
  have hT : ContDiffAt ℝ 1 T a := by
    have hp : ContDiffAt ℝ 1 (fun p => (P p,f p)) a :=
      P.contDiff.contDiffAt.prodMk hf
    exact composeOne hp L.contDiff.contDiffAt
  let R := hT.localInverse (f' := e) de one_ne_zero
  have hR : ContDiffAt ℝ 1 R (T a) :=
    hT.to_localInverse (f' := e) de one_ne_zero
  have hs : HasStrictFDerivAt T (e : (ℝ × E) →L[ℝ] (ℝ × E)) a :=
    hT.hasStrictFDerivAt de one_ne_zero
  have hl : ∀ᶠ p in 𝓝 a, R (T p) = p :=
    HasStrictFDerivAt.eventually_left_inverse (f' := e) hs
  have hr : ∀ᶠ y in 𝓝 (T a), T (R y) = y :=
    HasStrictFDerivAt.eventually_right_inverse (f' := e) hs
  have htr : Tendsto R (𝓝 (T a)) (𝓝 a) :=
    HasStrictFDerivAt.localInverse_tendsto (f' := e) hs
  have hl' : ∀ᶠ p in 𝓝 a, ∀ᶠ q in 𝓝 p, R (T q) = q := by
    obtain ⟨s,hsub,ho,ha⟩ := mem_nhds_iff.mp
      (show {q | R (T q) = q} ∈ 𝓝 a from hl)
    filter_upwards [ho.mem_nhds ha] with p hp
    exact Filter.mem_of_superset (ho.mem_nhds hp) hsub
  let g (y : ℝ × E) := (R y).1
  have hg : ∀ᶠ y in 𝓝 (T a), DifferentiableAt ℝ g y ∧
      ∀ k : K, fderiv ℝ g y k.val = 0 := by
    filter_upwards [hr,differentiableNear hR,htr.eventually hl',
      htr.eventually hmov,htr.eventually (differentiableNear hf)]
      with y hy hd hleft hj hfy
    have hd' : DifferentiableAt ℝ R (T (R y)) := by
      rw [hy]
      exact hd
    have h := inverseVertical P L hL T R (R y) (fderiv ℝ f (R y))
      (dt _ hfy) hleft hd' hj
    rw [hy] at h
    exact h
  obtain ⟨r,hr₀,hball⟩ := Metric.mem_nhds_iff.mp
    (show {y | DifferentiableAt ℝ g y ∧ ∀ k : K, fderiv ℝ g y k.val = 0}
      ∈ 𝓝 (T a) from hg)
  let U := {p | R (T p) = p ∧ T p ∈ Metric.ball (T a) r}
  have hb : ∀ᶠ p in 𝓝 a, T p ∈ Metric.ball (T a) r :=
    hT.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr₀)
  have hu : U ∈ 𝓝 a := hl.and hb
  refine ⟨U,hu,?_⟩
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ he
  have hdiff : T q - T p ∈ K := by
    have hpair : (P q,f q) - (P p,f p) = (P (q-p),(0 : F)) := by
      apply Prod.ext
      · exact (map_sub P q p).symm
      · exact sub_eq_zero.mpr he.symm
    change L (P q,f q) - L (P p,f p) ∈ K
    rw [← map_sub,hpair,hL]
    exact (P (q-p)).property
  have h := equalAlongKernel g K (convex_ball (T a) r)
    (fun _ hy => hball hy) hp' hq' hdiff
  change (R (T p)).1 = (R (T q)).1 at h
  rw [hp,hq] at h
  exact h

end Calculus

section GroupCoordinates

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite products in the identity chart cover a connected group. -/
private def chartWord (c : OpenPartialHomeomorph G E) :
    ℕ → (ℕ → ↥(c.target)) → G
  | 0, _ => 1
  | n+1, x => c.symm (x 0).val * chartWord c n (fun i => x (i+1))

private theorem chartWordContinuous (c : OpenPartialHomeomorph G E) (n : ℕ) :
    Continuous (chartWord c n) := by
  induction n with
  | zero =>
    exact (show Continuous (fun _ : ℕ → ↥(c.target) => (1 : G)) from continuous_const)
  | succ n ih =>
    have hs : Continuous (fun x : ↥(c.target) => c.symm x.val) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (c.symm.continuousAt x.property).tendsto.comp
        (continuous_subtype_val.tendsto x)
    have h₀ : Continuous (fun x : ℕ → ↥(c.target) => x 0) := continuous_apply _
    have ht : Continuous (fun x : ℕ → ↥(c.target) => fun i : ℕ => x (i+1)) :=
      continuous_pi fun i => continuous_apply (i+1)
    exact (hs.comp h₀).mul (ih.comp ht)

private theorem chartWordCover [ConnectedSpace G]
    {c : OpenPartialHomeomorph G E} (hc : (1 : G) ∈ c.source) :
    ∀ g : G, ∃ (n : ℕ) (x : ℕ → ↥(c.target)), chartWord c n x = g := by
  classical
  let S : Set G := {g | ∃ (n : ℕ) (x : ℕ → ↥(c.target)), chartWord c n x = g}
  have step (g u : G) (hg : g ∈ S) (hu : u ∈ c.source) : u*g ∈ S := by
    obtain ⟨n,x,hx⟩ := hg
    let y : ℕ → ↥(c.target) := fun j => match j with
      | 0 => ⟨c u,c.map_source hu⟩
      | i+1 => x i
    refine ⟨n+1,y,?_⟩
    change c.symm (c u) * chartWord c n x = u*g
    rw [c.left_inv hu,hx]
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    have h : ContinuousAt (fun y : G => y*g⁻¹) g :=
      continuousAt_id.mul continuousAt_const
    have hm : g*g⁻¹ ∈ c.source := by
      rw [mul_inv_cancel]
      exact hc
    have hs : ∀ᶠ y in 𝓝 g, y*g⁻¹ ∈ c.source :=
      h.preimage_mem_nhds (c.open_source.mem_nhds hm)
    filter_upwards [hs] with y hy
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using step g (y*g⁻¹) hg hy
  have hco : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    have hi : ContinuousAt (fun y : G => y⁻¹) g := continuousAt_id.inv
    have h : ContinuousAt (fun y : G => g*y⁻¹) g := continuousAt_const.mul hi
    have hm : g*g⁻¹ ∈ c.source := by
      rw [mul_inv_cancel]
      exact hc
    have hs : ∀ᶠ y in 𝓝 g, g*y⁻¹ ∈ c.source :=
      h.preimage_mem_nhds (c.open_source.mem_nhds hm)
    filter_upwards [hs] with y hy
    intro hys
    apply hg
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using step y (g*y⁻¹) hys hy
  have h₁ : (1 : G) ∈ S :=
    ⟨0,fun _ => ⟨c 1,c.map_source hc⟩,rfl⟩
  intro g
  change g ∈ S
  by_contra hg
  have hp : IsPreconnected (Set.univ : Set G) := isPreconnected_univ
  have hu : (Set.univ : Set G) ⊆ S ∪ Sᶜ := by
    intro x _
    exact Classical.em (x ∈ S)
  have h := hp S Sᶜ ho hco hu ⟨1,mem_univ _,h₁⟩ ⟨g,mem_univ _,hg⟩
  rw [Set.univ_inter] at h
  obtain ⟨x,hx,hx'⟩ := h
  exact hx' hx

private theorem countableWords [ConnectedSpace G] [FiniteDimensional ℝ E]
    {c : OpenPartialHomeomorph G E} (hc : (1 : G) ∈ c.source) :
    ∃ b : ℕ × ℕ → G, ∀ (a : G) (P : G → Prop),
      (∀ᶠ x in 𝓝 a, P x) → ∃ j, P (b j) := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let B := ℕ → ↥(c.target)
  letI : Nonempty B := ⟨fun _ => ⟨c 1,c.map_source hc⟩⟩
  let d := denseSeq B
  have hd : Dense (Set.range d) := denseRange_denseSeq B
  refine ⟨fun j => chartWord c j.1 (d j.2),?_⟩
  intro a P hP
  obtain ⟨n,x,hx⟩ := chartWordCover hc a
  rw [← hx] at hP
  have hm : ∀ᶠ y in 𝓝 x, P (chartWord c n y) :=
    ((chartWordContinuous c n).tendsto x).eventually hP
  obtain ⟨y,⟨m,he⟩,hy⟩ := denseHit hd hm
  refine ⟨(n,m),?_⟩
  change P (chartWord c n (d m))
  rw [he]
  exact hy

/-- If time were determined by the augmented orbit map on a
neighbourhood, each member of a countable dense family of translations
could account for at most one time. Baire excludes this possibility. -/
private theorem timeCollision [ConnectedSpace G] [FiniteDimensional ℝ E]
    {c : OpenPartialHomeomorph G E} (hc : (1 : G) ∈ c.source)
    {ι : Type*} (H : ℝ → ι → G) {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ))
    (fixed : ∀ t ∈ U, ∃ a : G, ∀ i, H t i = a⁻¹ * H 0 i * a)
    (V : Set (ℝ × G)) (hV : V ∈ 𝓝 ((0 : ℝ),(1 : G))) :
    ∃ p ∈ V, ∃ q ∈ V, p.1 ≠ q.1 ∧
      ∀ i, p.2 * H p.1 i * p.2⁻¹ = q.2 * H q.1 i * q.2⁻¹ := by
  classical
  obtain ⟨b,hb⟩ := countableWords hc
  obtain ⟨W,hsub,hopen,hw₀⟩ := mem_nhds_iff.mp hV
  by_contra bad
  let S (j : ℕ × ℕ) (p : ℝ × G) : Prop := p ∈ V ∧
    ∀ i, p.2 * H p.1 i * p.2⁻¹ = (b j)⁻¹ * H 0 i * b j
  have hsing (j : ℕ × ℕ) : ∃ r : ℝ, ∀ p, S j p → p.1 = r := by
    by_cases h : ∃ p, S j p
    · obtain ⟨p,hp⟩ := h
      refine ⟨p.1,?_⟩
      intro q hq
      by_contra hne
      exact bad ⟨q,hq.1,p,hp.1,hne,fun i => (hq.2 i).trans (hp.2 i).symm⟩
    · exact ⟨0,fun p hp => False.elim (h ⟨p,hp⟩)⟩
  let r (j : ℕ × ℕ) := Classical.choose (hsing j)
  have ho (j : ℕ × ℕ) : IsOpen (({r j} : Set ℝ)ᶜ) :=
    isClosed_singleton.isOpen_compl
  have hd (j : ℕ × ℕ) : Dense (({r j} : Set ℝ)ᶜ) := by
    intro t
    by_cases ht : t = r j
    · subst t
      exact mem_closure_iff_nhdsWithin_neBot.mpr inferInstance
    · apply subset_closure
      exact ht
  have avoid : Dense (⋂ j : ℕ × ℕ, ({r j} : Set ℝ)ᶜ) := by
    apply dense_iInter_of_isOpen <;> assumption
  have ht₀ : ContinuousAt (fun t : ℝ => (t,(1 : G))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), (t,(1 : G)) ∈ W :=
    ht₀.preimage_mem_nhds (hopen.mem_nhds hw₀)
  have htU : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ U := hU
  obtain ⟨t,ht,htu,htw⟩ := denseHit avoid (htU.and hn)
  obtain ⟨a,ha⟩ := fixed t htu
  have hi : ContinuousAt (fun x : G => x⁻¹) a := continuousAt_id.inv
  have hct : ContinuousAt (fun x : G => (t,x⁻¹*a)) a :=
    continuousAt_const.prodMk (hi.mul continuousAt_const)
  have hm : (t,a⁻¹*a) ∈ W := by
    rw [inv_mul_cancel]
    exact htw
  have hnear : ∀ᶠ x in 𝓝 a, (t,x⁻¹*a) ∈ W :=
    hct.preimage_mem_nhds (hopen.mem_nhds hm)
  obtain ⟨j,hj⟩ := hb a (fun x => (t,x⁻¹*a) ∈ W) hnear
  have hp : S j (t,(b j)⁻¹*a) := by
    refine ⟨hsub hj,?_⟩
    intro i
    change ((b j)⁻¹*a) * H t i * ((b j)⁻¹*a)⁻¹ =
      (b j)⁻¹ * H 0 i * b j
    rw [ha i]
    group
  have hne : t ≠ r j := Set.mem_iInter.mp ht j
  exact hne (Classical.choose_spec (hsing j) _ hp)

private def shiftCoord (c : OpenPartialHomeomorph G E) (l r : G) (x : E) : E :=
  c (l * c.symm x * r)

private def mulCoord (c : OpenPartialHomeomorph G E) (p : E × E) : E :=
  c (c.symm p.1 * c.symm p.2)

private def orbitWord (c : OpenPartialHomeomorph G E) (h : ℝ → G)
    (p : ℝ × E) : G :=
  c.symm p.2 * h p.1 * (c.symm p.2)⁻¹ * (h 0)⁻¹

private def orbitEntry (c : OpenPartialHomeomorph G E) (h : ℝ → G)
    (p : ℝ × E) : E := c (orbitWord c h p)

private def orbitTuple {ι : Type*} (c : OpenPartialHomeomorph G E)
    (H : ℝ → ι → G) (p : ℝ × E) (i : ι) : E :=
  orbitEntry c (fun t => H t i) p

private theorem orbitWordAt {c : OpenPartialHomeomorph G E}
    (hc : (1 : G) ∈ c.source) (h : ℝ → G) :
    orbitWord c h (0,c 1) = 1 := by
  change c.symm (c 1) * h 0 * (c.symm (c 1))⁻¹ * (h 0)⁻¹ = 1
  rw [c.left_inv hc]
  simp

private theorem orbitWordNear {c : OpenPartialHomeomorph G E}
    (hc : (1 : G) ∈ c.source) {h : ℝ → G} (hh : ContinuousAt h 0) :
    ∀ᶠ p in 𝓝 ((0 : ℝ),c 1), orbitWord c h p ∈ c.source := by
  let z := ((0 : ℝ),c 1)
  have hy : ContinuousAt (fun p : ℝ × E => c.symm p.2) z :=
    throughSecond z (c.symm.continuousAt (c.map_source hc))
  have ht : ContinuousAt (fun p : ℝ × E => h p.1) z := throughFirst z hh
  have hf : ContinuousAt (orbitWord c h) z :=
    ((hy.mul ht).mul hy.inv).mul continuousAt_const
  have hm : orbitWord c h z ∈ c.source := by
    change orbitWord c h (0,c 1) ∈ c.source
    rw [orbitWordAt hc]
    exact hc
  exact hf.preimage_mem_nhds (c.open_source.mem_nhds hm)

/-- A translated chart has injective differential, as follows from
its explicit local inverse. -/
private theorem shiftInjective {c : OpenPartialHomeomorph G E}
    (hc : (1 : G) ∈ c.source)
    (hs : ∀ (l r : G) (x : E), x ∈ c.target → l * c.symm x * r ∈ c.source →
      DifferentiableAt ℝ (shiftCoord c l r) x)
    (l r : G) (hm : l*r ∈ c.source) :
    DifferentiableAt ℝ (shiftCoord c l r) (c 1) ∧
      Function.Injective (fderiv ℝ (shiftCoord c l r) (c 1)) := by
  let u := c (1 : G)
  let f := shiftCoord c l r
  let g := shiftCoord c l⁻¹ r⁻¹
  have hu : u ∈ c.target := c.map_source hc
  have hu' : c.symm u = 1 := c.left_inv hc
  have ho : l * c.symm u * r ∈ c.source := by
    rw [hu',mul_one]
    exact hm
  have hf : DifferentiableAt ℝ f u := hs l r u hu ho
  have hfu : c.symm (f u) = l * c.symm u * r := c.left_inv ho
  have hgf : l⁻¹ * c.symm (f u) * r⁻¹ = 1 := by
    rw [hfu,hu']
    group
  have hg : DifferentiableAt ℝ g (f u) :=
    hs l⁻¹ r⁻¹ (f u) (c.map_source ho) (by
      rw [hgf]
      exact hc)
  have hpre : ContinuousAt (fun x => l * c.symm x * r) u :=
    (continuousAt_const.mul (c.symm.continuousAt hu)).mul continuousAt_const
  have hnear : ∀ᶠ x in 𝓝 u, l * c.symm x * r ∈ c.source :=
    hpre.preimage_mem_nhds (c.open_source.mem_nhds ho)
  have hi : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ E) u := by
    apply (hasFDerivAt_id u).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hu,hnear] with x hx hx'
    change c (l⁻¹ * c.symm (c (l * c.symm x * r)) * r⁻¹) = x
    rw [c.left_inv hx']
    have e : l⁻¹ * (l * c.symm x * r) * r⁻¹ = c.symm x := by group
    rw [e,c.right_inv hx]
  have he := (composeD hf.hasFDerivAt hg.hasFDerivAt).unique hi
  have hl : Function.LeftInverse (fderiv ℝ g (f u)) (fderiv ℝ f u) :=
    fun x => congrArg (fun A : E →L[ℝ] E => A x) he
  exact ⟨hf,hl.injective⟩

/-- Conjugating an initial stabilizer and translating it to the new
conjugator transports its infinitesimal action. -/
private theorem verticalAt {c : OpenPartialHomeomorph G E}
    (hc : (1 : G) ∈ c.source)
    (hs : ∀ (l r : G) (x : E), x ∈ c.target → l * c.symm x * r ∈ c.source →
      DifferentiableAt ℝ (shiftCoord c l r) x)
    (h : ℝ → G) (hh : ContinuousAt h 0)
    (p : ℝ × E) (hx : p.2 ∈ c.target) (hp : orbitWord c h p ∈ c.source)
    (a : G) (ha : h p.1 = a⁻¹ * h 0 * a)
    (hd₀ : DifferentiableAt ℝ (orbitEntry c h) (0,c 1))
    (hdp : DifferentiableAt ℝ (orbitEntry c h) p)
    (hψ : DifferentiableAt ℝ (shiftCoord c (c.symm p.2 * a⁻¹) a) (c 1))
    (v : E) (hv : fderiv ℝ (orbitEntry c h) (0,c 1) (0,v) = 0) :
    fderiv ℝ (orbitEntry c h) p
      (0,fderiv ℝ (shiftCoord c (c.symm p.2 * a⁻¹) a) (c 1) v) = 0 := by
  let u := c (1 : G)
  let b := c.symm p.2
  let l := b * a⁻¹
  let r := h 0 * a * b⁻¹ * (h 0)⁻¹
  let f := shiftCoord c l a
  let g := shiftCoord c l r
  let F := orbitEntry c h
  let y (x : E) := (p.1,f x)
  let z (x : E) := ((0 : ℝ),x)
  have hu : c.symm u = 1 := c.left_inv hc
  have htu : u ∈ c.target := c.map_source hc
  have hla : l * c.symm u * a = b := by
    rw [hu]
    dsimp only [l]
    group
  have hlr : l * c.symm u * r = orbitWord c h p := by
    change l * c.symm u * r = b * h p.1 * b⁻¹ * (h 0)⁻¹
    rw [hu,ha]
    dsimp only [l,r]
    group
  have hy₀ : y u = p := by
    change (p.1,c (l * c.symm u * a)) = p
    rw [hla]
    exact Prod.ext rfl (c.right_inv hx)
  have hz₀ : F (z u) = u := congrArg (fun w : G => c w) (orbitWordAt hc h)
  have hf : DifferentiableAt ℝ f u := hψ
  have hg : DifferentiableAt ℝ g (F (z u)) := by
    rw [hz₀]
    exact hs l r u htu (by
      rw [hlr]
      exact hp)
  have hdY : DifferentiableAt ℝ F (y u) := by
    rw [hy₀]
    exact hdp
  have hdZ : DifferentiableAt ℝ F (z u) := hd₀
  have dc₀ : HasFDerivAt (fun _ : E => (0 : ℝ)) (0 : E →L[ℝ] ℝ) u :=
    hasFDerivAt_const _ _
  have dcp : HasFDerivAt (fun _ : E => p.1) (0 : E →L[ℝ] ℝ) u :=
    hasFDerivAt_const _ _
  have dy : HasFDerivAt y ((0 : E →L[ℝ] ℝ).prod (fderiv ℝ f u)) u :=
    dcp.prodMk hf.hasFDerivAt
  have dz : HasFDerivAt z
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) u :=
    dc₀.prodMk (hasFDerivAt_id u)
  have heq : (F ∘ y) =ᶠ[𝓝 u] (g ∘ (F ∘ z)) := by
    have hpre : ContinuousAt (fun x => l * c.symm x * a) u :=
      (continuousAt_const.mul (c.symm.continuousAt htu)).mul continuousAt_const
    have hm : l * c.symm u * a ∈ c.source := by
      rw [hla]
      exact c.map_target hx
    have h₁ : ∀ᶠ x in 𝓝 u, l * c.symm x * a ∈ c.source :=
      hpre.preimage_mem_nhds (c.open_source.mem_nhds hm)
    have h₂ : ∀ᶠ x in 𝓝 u, orbitWord c h (z x) ∈ c.source :=
      dz.continuousAt.tendsto.eventually (orbitWordNear hc hh)
    filter_upwards [h₁,h₂] with x hx₁ hx₂
    change c (c.symm (c (l * c.symm x * a)) * h p.1 *
        (c.symm (c (l * c.symm x * a)))⁻¹ * (h 0)⁻¹) =
      c (l * c.symm (c (orbitWord c h (z x))) * r)
    rw [c.left_inv hx₁,c.left_inv hx₂,ha]
    apply congrArg (fun w : G => c w)
    dsimp only [orbitWord,z,l,r]
    group
  have hleft := composeD dy hdY.hasFDerivAt
  have hright := composeD (composeD dz hdZ.hasFDerivAt) hg.hasFDerivAt
  have he := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hval : fderiv ℝ F (y u) (0,fderiv ℝ f u v) =
      fderiv ℝ g (F (z u)) (fderiv ℝ F (z u) (0,v)) :=
    congrArg (fun A : E →L[ℝ] E => A v) he
  change fderiv ℝ F (z u) (0,v) = 0 at hv
  rw [hy₀,hv,map_zero] at hval
  exact hval

private theorem tupleCoordinate {ι : Type*} [Fintype ι]
    {c : OpenPartialHomeomorph G E} {H : ℝ → ι → G} {p : ℝ × E}
    (hp : DifferentiableAt ℝ (orbitTuple c H) p) (i : ι) :
    DifferentiableAt ℝ (orbitEntry c (fun t => H t i)) p ∧
      ∀ w, fderiv ℝ (orbitEntry c (fun t => H t i)) p w =
        (fderiv ℝ (orbitTuple c H) p w) i := by
  let L : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj i
  have h : HasFDerivAt (orbitEntry c (fun t => H t i))
      (L.comp (fderiv ℝ (orbitTuple c H) p)) p :=
    composeD hp.hasFDerivAt L.hasFDerivAt
  exact ⟨h.differentiableAt,fun w =>
    congrArg (fun A : (ℝ × E) →L[ℝ] E => A w) h.fderiv⟩

private theorem tupleTransport {ι : Type*} [Fintype ι]
    {c : OpenPartialHomeomorph G E} (hc : (1 : G) ∈ c.source)
    (hs : ∀ (l r : G) (x : E), x ∈ c.target → l * c.symm x * r ∈ c.source →
      DifferentiableAt ℝ (shiftCoord c l r) x)
    (H : ℝ → ι → G) {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ))
    (hcont : ∀ i, ContinuousAt (fun t => H t i) 0)
    (fixed : ∀ t ∈ U, ∃ a : G, ∀ i, H t i = a⁻¹ * H 0 i * a)
    (hf : ContDiffAt ℝ 1 (orbitTuple c H) (0,c 1))
    (vert : ∀ k : (fderiv ℝ (orbitTuple c H) (0,c 1)).toLinearMap.ker,
      k.val.1 = 0) :
    ∀ᶠ p in 𝓝 ((0 : ℝ),c 1),
      ∃ J : (fderiv ℝ (orbitTuple c H) (0,c 1)).toLinearMap.ker →ₗ[ℝ] (ℝ × E),
        Function.Injective J ∧ ∀ k, (J k).1 = 0 ∧
          fderiv ℝ (orbitTuple c H) p (J k) = 0 := by
  classical
  let z := ((0 : ℝ),c 1)
  let K := (fderiv ℝ (orbitTuple c H) z).toLinearMap.ker
  have hsrc : ∀ᶠ p in 𝓝 z, ∀ i, orbitWord c (fun t => H t i) p ∈ c.source := by
    rw [eventually_all]
    intro i
    exact orbitWordNear hc (hcont i)
  have hfst : ContinuousAt (fun p : ℝ × E => p.1) z := continuousAt_fst
  have hsnd : ContinuousAt (fun p : ℝ × E => p.2) z := continuousAt_snd
  have ht : ∀ᶠ p in 𝓝 z, p.1 ∈ U := hfst.preimage_mem_nhds hU
  have hx : ∀ᶠ p in 𝓝 z, p.2 ∈ c.target :=
    hsnd.preimage_mem_nhds (c.open_target.mem_nhds (c.map_source hc))
  filter_upwards [hsrc,ht,hx,differentiableNear hf] with p hp ht' hx' hdp
  obtain ⟨a,ha⟩ := fixed p.1 ht'
  let l := c.symm p.2 * a⁻¹
  have hl : l*a ∈ c.source := by
    have e : l*a = c.symm p.2 := by
      dsimp only [l]
      group
    rw [e]
    exact c.map_target hx'
  obtain ⟨hd,hinj⟩ := shiftInjective hc hs l a hl
  let B := fderiv ℝ (shiftCoord c l a) (c 1)
  let J : K →ₗ[ℝ] (ℝ × E) := (0 : K →ₗ[ℝ] ℝ).prod
    (B.toLinearMap.comp ((LinearMap.snd ℝ ℝ E).comp K.subtype))
  refine ⟨J,?_,?_⟩
  · intro k k' he
    apply Subtype.ext
    apply Prod.ext
    · exact (vert k).trans (vert k').symm
    · exact hinj (congrArg Prod.snd he)
  · intro k
    refine ⟨rfl,?_⟩
    funext i
    have d₀ := tupleCoordinate (hf.differentiableAt one_ne_zero) i
    have dp := tupleCoordinate hdp i
    have hki : fderiv ℝ (orbitEntry c (fun t => H t i)) z (0,k.val.2) = 0 := by
      have eq : ((0 : ℝ),k.val.2) = k.val := Prod.ext (vert k).symm rfl
      have hk : fderiv ℝ (orbitTuple c H) z k.val = 0 := k.property
      rw [eq]
      exact (d₀.2 k.val).trans (congrFun hk i)
    have hi := verticalAt hc hs (fun t => H t i) (hcont i) p hx' (hp i)
      a (ha i) d₀.1 dp.1 hd k.val.2 hki
    exact (dp.2 (J k)).symm.trans hi

/-- A nonvertical kernel vector yields the simultaneous infinitesimal
conjugator after division by its time component. -/
private theorem finiteTuple [ConnectedSpace G] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {c : OpenPartialHomeomorph G E} (hc : (1 : G) ∈ c.source)
    (hs : ∀ (l r : G) (x : E), x ∈ c.target → l * c.symm x * r ∈ c.source →
      DifferentiableAt ℝ (shiftCoord c l r) x)
    (H : ℝ → ι → G) {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ))
    (hcont : ∀ i, ContinuousAt (fun t => H t i) 0)
    (hsm : ∀ i, ContDiffAt ℝ 1 (orbitEntry c (fun t => H t i)) (0,c 1))
    (fixed : ∀ t ∈ U, ∃ a : G, ∀ i, H t i = a⁻¹ * H 0 i * a) :
    ∃ v : E, ∀ i, fderiv ℝ (orbitEntry c (fun t => H t i)) (0,c 1) (1,v) = 0 := by
  classical
  let z := ((0 : ℝ),c 1)
  have hf : ContDiffAt ℝ 1 (orbitTuple c H) z := by
    change ContDiffAt ℝ 1
      (fun p : ℝ × E => fun i : ι => orbitEntry c (fun t => H t i) p) z
    rw [contDiffAt_pi]
    intro i
    exact hsm i
  let K := (fderiv ℝ (orbitTuple c H) z).toLinearMap.ker
  by_contra bad
  have vert (k : K) : k.val.1 = 0 := by
    obtain ⟨⟨t,v⟩,hk⟩ := k
    change t = 0
    change fderiv ℝ (orbitTuple c H) z (t,v) = 0 at hk
    by_contra ht
    apply bad
    refine ⟨t⁻¹ • v,?_⟩
    intro i
    have he : ((1 : ℝ),t⁻¹ • v) = t⁻¹ • (t,v) := by
      apply Prod.ext
      · exact (inv_mul_cancel₀ ht).symm
      · rfl
    have hz : fderiv ℝ (orbitTuple c H) z (1,t⁻¹ • v) = 0 := by
      rw [he,map_smul,hk,smul_zero]
    exact ((tupleCoordinate (hf.differentiableAt one_ne_zero) i).2 (1,t⁻¹ • v)).trans
      (congrFun hz i)
  have hmov := tupleTransport hc hs H hU hcont fixed hf vert
  obtain ⟨N,hN,huniq⟩ := localTime (orbitTuple c H) z hf hmov
  let r (p : ℝ × G) := (p.1,c p.2)
  let V := {p : ℝ × G | p.2 ∈ c.source ∧ r p ∈ N}
  let w := ((0 : ℝ),(1 : G))
  have hcs : ContinuousAt (fun p : ℝ × G => c p.2) w :=
    throughSecond w (c.continuousAt hc)
  have hcr : ContinuousAt r w := continuousAt_fst.prodMk hcs
  have hproj : ContinuousAt (fun p : ℝ × G => p.2) w := continuousAt_snd
  have hv₁ : ∀ᶠ p in 𝓝 w, p.2 ∈ c.source :=
    hproj.preimage_mem_nhds (c.open_source.mem_nhds hc)
  have hv₂ : ∀ᶠ p in 𝓝 w, r p ∈ N := hcr.preimage_mem_nhds hN
  have hV : V ∈ 𝓝 w := hv₁.and hv₂
  obtain ⟨p,hp,q,hq,hne,he⟩ := timeCollision hc H hU fixed V hV
  apply hne
  refine huniq (r p) hp.2 (r q) hq.2 ?_
  funext i
  change c (c.symm (c p.2) * H p.1 i * (c.symm (c p.2))⁻¹ * (H 0 i)⁻¹) =
    c (c.symm (c q.2) * H q.1 i * (c.symm (c q.2))⁻¹ * (H 0 i)⁻¹)
  rw [c.left_inv hp.1,c.left_inv hq.1,he i]

/-- The two coordinate axes give the differential of multiplication
at the identity pair in an arbitrary identity chart. -/
private theorem mulDifferential {c : OpenPartialHomeomorph G E}
    (hc : (1 : G) ∈ c.source)
    (hm : DifferentiableAt ℝ (mulCoord c) (c 1,c 1)) (v w : E) :
    fderiv ℝ (mulCoord c) (c 1,c 1) (v,w) = v+w := by
  let u := c (1 : G)
  let D := fderiv ℝ (mulCoord c) (u,u)
  have hu : c.symm u = 1 := c.left_inv hc
  have ht : u ∈ c.target := c.map_source hc
  have hi : HasFDerivAt id (ContinuousLinearMap.id ℝ E) u := hasFDerivAt_id u
  have hconst : HasFDerivAt (fun _ : E => u) (0 : E →L[ℝ] E) u :=
    hasFDerivAt_const _ _
  have el : (mulCoord c ∘ (fun x : E => (x,u))) =ᶠ[𝓝 u] id := by
    filter_upwards [c.open_target.mem_nhds ht] with x hx
    change c (c.symm x * c.symm u) = x
    rw [hu,mul_one,c.right_inv hx]
  have er : (mulCoord c ∘ (fun x : E => (u,x))) =ᶠ[𝓝 u] id := by
    filter_upwards [c.open_target.mem_nhds ht] with x hx
    change c (c.symm u * c.symm x) = x
    rw [hu,one_mul,c.right_inv hx]
  have dx : HasFDerivAt (fun x : E => (x,u))
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) u :=
    hi.prodMk hconst
  have dy : HasFDerivAt (fun x : E => (u,x))
      ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) u :=
    hconst.prodMk hi
  have hl := (composeD dx hm.hasFDerivAt).unique (hi.congr_of_eventuallyEq el)
  have hr := (composeD dy hm.hasFDerivAt).unique (hi.congr_of_eventuallyEq er)
  have hv : D (v,0) = v := congrArg (fun A : E →L[ℝ] E => A v) hl
  have hw : D (0,w) = w := congrArg (fun A : E →L[ℝ] E => A w) hr
  have e : (v,w) = (v,(0 : E)) + ((0 : E),w) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  change D (v,w) = v+w
  rw [e,map_add,hv,hw]

/-- Differentiating the identity
`(b H_t b⁻¹ H₀⁻¹) (H₀ b H₀⁻¹) = b (H_t H₀⁻¹)`
implements right translation and fixes the sign of the adjoint term. -/
private theorem entryEquation {c : OpenPartialHomeomorph G E}
    (hc : (1 : G) ∈ c.source)
    (hm : DifferentiableAt ℝ (mulCoord c) (c 1,c 1))
    (h : ℝ → G) (hh : ContinuousAt h 0)
    (hd : DifferentiableAt ℝ (orbitEntry c h) (0,c 1))
    (had : DifferentiableAt ℝ (shiftCoord c (h 0) (h 0)⁻¹) (c 1))
    (v : E) (hv : fderiv ℝ (orbitEntry c h) (0,c 1) (1,v) = 0) :
    deriv (fun t => c (h t * (h 0)⁻¹)) 0 =
      fderiv ℝ (shiftCoord c (h 0) (h 0)⁻¹) (c 1) v - v := by
  let u := c (1 : G)
  let z := ((0 : ℝ),u)
  let m := mulCoord c
  let F := orbitEntry c h
  let A := shiftCoord c (h 0) (h 0)⁻¹
  let Y (t : ℝ) := c (h t * (h 0)⁻¹)
  have hu : c.symm u = 1 := c.left_inv hc
  have hy : (fun t : ℝ => F (t,u)) = Y := by
    funext t
    change c (c.symm u * h t * (c.symm u)⁻¹ * (h 0)⁻¹) = c (h t * (h 0)⁻¹)
    rw [hu,one_mul,inv_one,mul_one]
  have hY : DifferentiableAt ℝ Y 0 := by
    rw [← hy]
    have hi : DifferentiableAt ℝ (fun t : ℝ => (t,u)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const u)
    have dh := composeD hi.hasFDerivAt hd.hasFDerivAt
    exact dh.differentiableAt
  let s := ContinuousLinearMap.snd ℝ ℝ E
  let t := ContinuousLinearMap.fst ℝ ℝ E
  let B (p : ℝ × E) := (F p,A p.2)
  let C (p : ℝ × E) := (p.2,Y p.1)
  have ds : HasFDerivAt (fun p : ℝ × E => p.2) s z := s.hasFDerivAt
  have dt : HasFDerivAt (fun p : ℝ × E => p.1) t z := t.hasFDerivAt
  have da := composeD ds had.hasFDerivAt
  have dy := composeD dt hY.hasFDerivAt
  have dB : HasFDerivAt B
      ((fderiv ℝ F z).prod ((fderiv ℝ A u).comp s)) z :=
    hd.hasFDerivAt.prodMk da
  have dC : HasFDerivAt C (s.prod ((fderiv ℝ Y 0).comp t)) z :=
    ds.prodMk dy
  have hB : B z = (u,u) := by
    change (c (orbitWord c h (0,c 1)),c (h 0 * c.symm u * (h 0)⁻¹)) = (c 1,c 1)
    rw [orbitWordAt hc,hu,mul_one,mul_inv_cancel]
  have hC : C z = (u,u) := by
    change (u,c (h 0 * (h 0)⁻¹)) = (u,c 1)
    rw [mul_inv_cancel]
  have dmB : DifferentiableAt ℝ m (B z) := by
    rw [hB]
    exact hm
  have dmC : DifferentiableAt ℝ m (C z) := by
    rw [hC]
    exact hm
  have hsym : ContinuousAt (fun p : ℝ × E => c.symm p.2) z :=
    throughSecond z (c.symm.continuousAt (c.map_source hc))
  have htime : ContinuousAt (fun p : ℝ × E => h p.1) z := throughFirst z hh
  have h₁ : ∀ᶠ p in 𝓝 z, h 0 * c.symm p.2 * (h 0)⁻¹ ∈ c.source := by
    have hct : ContinuousAt (fun p : ℝ × E => h 0 * c.symm p.2 * (h 0)⁻¹) z :=
      (continuousAt_const.mul hsym).mul continuousAt_const
    have hmem : h 0 * c.symm z.2 * (h 0)⁻¹ ∈ c.source := by
      change h 0 * c.symm u * (h 0)⁻¹ ∈ c.source
      rw [hu,mul_one,mul_inv_cancel]
      exact hc
    exact hct.preimage_mem_nhds (c.open_source.mem_nhds hmem)
  have h₂ : ∀ᶠ p in 𝓝 z, h p.1 * (h 0)⁻¹ ∈ c.source := by
    have hct : ContinuousAt (fun p : ℝ × E => h p.1 * (h 0)⁻¹) z :=
      htime.mul continuousAt_const
    have hmem : h z.1 * (h 0)⁻¹ ∈ c.source := by
      change h 0 * (h 0)⁻¹ ∈ c.source
      rw [mul_inv_cancel]
      exact hc
    exact hct.preimage_mem_nhds (c.open_source.mem_nhds hmem)
  have eq : (m ∘ B) =ᶠ[𝓝 z] (m ∘ C) := by
    filter_upwards [orbitWordNear hc hh,h₁,h₂] with p hp hp₁ hp₂
    change c (c.symm (c (orbitWord c h p)) *
        c.symm (c (h 0 * c.symm p.2 * (h 0)⁻¹))) =
      c (c.symm p.2 * c.symm (c (h p.1 * (h 0)⁻¹)))
    rw [c.left_inv hp,c.left_inv hp₁,c.left_inv hp₂]
    apply congrArg (fun w : G => c w)
    unfold orbitWord
    group
  have de := (composeD dB dmB.hasFDerivAt).unique
    ((composeD dC dmC.hasFDerivAt).congr_of_eventuallyEq eq)
  have e : fderiv ℝ m (B z) (fderiv ℝ F z (1,v),fderiv ℝ A u v) =
      fderiv ℝ m (C z) (v,deriv Y 0) :=
    congrArg (fun D : (ℝ × E) →L[ℝ] E => D (1,v)) de
  have hsum (a b : E) : fderiv ℝ m (u,u) (a,b) = a+b :=
    mulDifferential hc hm a b
  change fderiv ℝ F z (1,v) = 0 at hv
  simp only [hB,hC,hv,hsum,zero_add] at e
  change deriv Y 0 = fderiv ℝ A u v - v
  rw [e]
  abel

end GroupCoordinates

section LieCharts

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace E G] [LieGroup 𝓘(ℂ,E) ∞ G]

private theorem realOne {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {f : V → E} {x : V} (hf : ContDiffAt ℂ ∞ f x) :
    ContDiffAt ℝ 1 f x := by
  have h : ContDiffAt ℂ 1 f x := hf.of_le (by simp)
  exact h.restrict_scalars ℝ

private theorem inverseChart {a : G} {x : E}
    (hx : x ∈ (chartAt E a).target) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a).symm x := by
  have h : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (chartAt E a).symm (chartAt E a).target :=
    contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ,E)) a)
  exact (h x hx).contMDiffAt ((chartAt E a).open_target.mem_nhds hx)

private theorem inIdentityChart {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {f : V → G} {x : V}
    (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ f x)
    (hx : f x ∈ (chartAt E (1 : G)).source) :
    ContDiffAt ℂ ∞ (fun y => chartAt E (1 : G) (f y)) x := by
  have h : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (extChartAt 𝓘(ℂ,E) (1 : G)) (chartAt E (1 : G)).source :=
    contMDiffOn_extChartAt
  have hd := (h (f x) hx).contMDiffAt
    ((chartAt E (1 : G)).open_source.mem_nhds hx)
  exact contMDiffAt_iff_contDiffAt.mp (hd.comp x hf)

private theorem shiftSmooth (l r : G) (x : E)
    (hx : x ∈ (chartAt E (1 : G)).target)
    (hm : l * (chartAt E (1 : G)).symm x * r ∈ (chartAt E (1 : G)).source) :
    ContDiffAt ℂ ∞ (shiftCoord (chartAt E (1 : G)) l r) x := by
  have hl : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : E => l) x :=
    contMDiffAt_const
  have hr : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : E => r) x :=
    contMDiffAt_const
  exact inIdentityChart ((hl.mul (inverseChart hx)).mul hr) hm

private theorem pulledChart (a : G) (p : E × E) (D : (E × E) →L[ℂ] E)
    (h : D p ∈ (chartAt E a).target) :
    ContMDiffAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) ∞
      (fun q => (chartAt E a).symm (D q)) p := by
  have hd : ContMDiffAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) ∞ D p :=
    contMDiffAt_iff_contDiffAt.mpr D.contDiff.contDiffAt
  exact (inverseChart h).comp p hd

private theorem mulSmooth :
    ContDiffAt ℂ ∞ (mulCoord (chartAt E (1 : G)))
      (chartAt E (1 : G) 1,chartAt E (1 : G) 1) := by
  let c := chartAt E (1 : G)
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  let p := (c 1,c 1)
  have h₁ := pulledChart (1 : G) p (ContinuousLinearMap.fst ℂ E E)
    (c.map_source hc)
  have h₂ := pulledChart (1 : G) p (ContinuousLinearMap.snd ℂ E E)
    (c.map_source hc)
  have hm : c.symm (c 1) * c.symm (c 1) ∈ c.source := by
    rw [c.left_inv hc,mul_one]
    exact hc
  exact inIdentityChart (h₁.mul h₂) hm

private def wordMap (c d : OpenPartialHomeomorph G E) (a : G) (p : E × E) : E :=
  c (c.symm p.2 * d.symm p.1 * (c.symm p.2)⁻¹ * a⁻¹)

private theorem wordSmooth (a : G) :
    ContDiffAt ℂ ∞ (wordMap (chartAt E (1 : G)) (chartAt E a) a)
      (chartAt E a a,chartAt E (1 : G) 1) := by
  let c := chartAt E (1 : G)
  let d := chartAt E a
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have ha : a ∈ d.source := mem_chart_source E _
  let p := (d a,c 1)
  have hx := pulledChart a p (ContinuousLinearMap.fst ℂ E E) (d.map_source ha)
  have hy := pulledChart (1 : G) p (ContinuousLinearMap.snd ℂ E E) (c.map_source hc)
  have hi : ContMDiffAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) ∞
      (fun _ : E × E => a⁻¹) p := contMDiffAt_const
  have hm : c.symm (c 1) * d.symm (d a) * (c.symm (c 1))⁻¹ * a⁻¹ ∈ c.source := by
    rw [c.left_inv hc,d.left_inv ha,one_mul,inv_one,mul_one,mul_inv_cancel]
    exact hc
  exact inIdentityChart (((hy.mul hx).mul hy.inv).mul hi) hm

/-- Smoothness of the augmented orbit map follows from the Lie group
laws and the smooth real curve in its preferred chart. -/
private theorem orbitEntrySmooth (h : ℝ → G) (hh : ContinuousAt h 0)
    (hd : ContDiffAt ℝ ∞ (fun t => chartAt E (h 0) (h t)) 0) :
    ContDiffAt ℝ 1 (orbitEntry (chartAt E (1 : G)) h)
      (0,chartAt E (1 : G) 1) := by
  let c := chartAt E (1 : G)
  let d := chartAt E (h 0)
  let z := ((0 : ℝ),c 1)
  let Y (p : ℝ × E) := (d (h p.1),p.2)
  have h₁ : ContDiffAt ℝ 1 (fun t => d (h t)) z.1 := hd.of_le (by simp)
  have hfst : ContDiffAt ℝ 1 (fun p : ℝ × E => p.1) z :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt
  have hsnd : ContDiffAt ℝ 1 (fun p : ℝ × E => p.2) z :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt
  have hY : ContDiffAt ℝ 1 Y z := (composeOne hfst h₁).prodMk hsnd
  have hw : ContDiffAt ℝ 1 (wordMap c d (h 0)) (Y z) :=
    realOne (wordSmooth (E := E) (h 0))
  have ht : ContinuousAt (fun p : ℝ × E => h p.1) z := throughFirst z hh
  have ha : h 0 ∈ d.source := mem_chart_source E _
  have hs : ∀ᶠ p in 𝓝 z, h p.1 ∈ d.source :=
    ht.preimage_mem_nhds (d.open_source.mem_nhds ha)
  have he : orbitEntry c h =ᶠ[𝓝 z] (wordMap c d (h 0) ∘ Y) := by
    filter_upwards [hs] with p hp
    change c (c.symm p.2 * h p.1 * (c.symm p.2)⁻¹ * (h 0)⁻¹) =
      c (c.symm p.2 * d.symm (d (h p.1)) * (c.symm p.2)⁻¹ * (h 0)⁻¹)
    rw [d.left_inv hp]
  exact (composeOne hY hw).congr_of_eventuallyEq he

/-- Infinitesimal simultaneous conjugacy of fixed monodromy.

For the isomonodromic lift of a stable G-Higgs bundle along a base
curve of velocity [ν], the marking identifies all based loops and the
base frame gives H. The hypotheses express smooth dependence in local
coordinates and preservation of its simultaneous conjugacy class.

The existential vector belongs to the actual tangent space at the
group identity. In its chart realization the left side is the right
logarithmic derivative of H. The complex differential on the right
is the adjoint action of H at time zero. -/
theorem simultaneousInnerDerivative [ConnectedSpace G] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] {p : X}
    (H : ℝ → Path p p → G)
    {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ))
    (smooth : ∀ γ, ∀ t ∈ U, ContinuousAt (fun r => H r γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt E (H t γ) (H r γ)) t)
    (fixed : ∀ t ∈ U, ∃ a : G, ∀ γ, H t γ = a⁻¹ * H 0 γ * a) :
    ∃ v : TangentSpace 𝓘(ℂ,E) (1 : G), ∀ γ : Path p p,
      deriv (fun t => chartAt E (1 : G) (H t γ * (H 0 γ)⁻¹)) 0 =
        fderiv ℂ (fun x : E => chartAt E (1 : G)
          (H 0 γ * (chartAt E (1 : G)).symm x * (H 0 γ)⁻¹))
          (chartAt E (1 : G) 1) (show E from v) - (show E from v) := by
  classical
  let c := chartAt E (1 : G)
  let z := ((0 : ℝ),c 1)
  let h (γ : Path p p) (t : ℝ) := H t γ
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have h₀ : (0 : ℝ) ∈ U := mem_of_mem_nhds hU
  have hcont (γ : Path p p) : ContinuousAt (h γ) 0 := (smooth γ 0 h₀).1
  have hsm (γ : Path p p) : ContDiffAt ℝ 1 (orbitEntry c (h γ)) z :=
    orbitEntrySmooth (h γ) (hcont γ) (smooth γ 0 h₀).2
  have hshift : ∀ (l r : G) (x : E), x ∈ c.target → l * c.symm x * r ∈ c.source →
      DifferentiableAt ℝ (shiftCoord c l r) x := by
    intro l r x hx hm
    exact (realOne (shiftSmooth l r x hx hm)).differentiableAt one_ne_zero
  -- Homogenizing by the time coordinate turns affine solution sets
  -- into linear subspaces of the finite-dimensional product.
  let K (γ : Path p p) : Submodule ℝ (ℝ × E) :=
    (fderiv ℝ (orbitEntry c (h γ)) z).toLinearMap.ker
  obtain ⟨s,hs⟩ := finitelyDetermined K
  let F (t : ℝ) (i : ↥s) := H t i.val
  have hf : ∀ t ∈ U, ∃ a : G, ∀ i : ↥s, F t i = a⁻¹ * F 0 i * a := by
    intro t ht
    obtain ⟨a,ha⟩ := fixed t ht
    exact ⟨a,fun i => ha i.val⟩
  obtain ⟨v,hv⟩ := finiteTuple hc hshift F hU
    (fun i => hcont i.val) (fun i => hsm i.val) hf
  have hall : ∀ γ, fderiv ℝ (orbitEntry c (h γ)) z (1,v) = 0 :=
    hs (1,v) (fun γ hγ => hv ⟨γ,hγ⟩)
  have hm : DifferentiableAt ℝ (mulCoord c) (c 1,c 1) :=
    (realOne (mulSmooth (G := G) (E := E))).differentiableAt one_ne_zero
  refine ⟨(show TangentSpace 𝓘(ℂ,E) (1 : G) from v),?_⟩
  intro γ
  let a := H 0 γ
  have ha : a * c.symm (c 1) * a⁻¹ ∈ c.source := by
    rw [c.left_inv hc,mul_one,mul_inv_cancel]
    exact hc
  have hA : ContDiffAt ℂ ∞ (shiftCoord c a a⁻¹) (c 1) :=
    shiftSmooth a a⁻¹ (c 1) (c.map_source hc) ha
  have hAr := (realOne hA).differentiableAt one_ne_zero
  have hformula := entryEquation hc hm (h γ) (hcont γ)
    ((hsm γ).differentiableAt one_ne_zero) hAr v (hall γ)
  -- Restriction of scalars preserves the value of the complex differential.
  have hcompat : fderiv ℝ (shiftCoord c a a⁻¹) (c 1) v =
      fderiv ℂ (shiftCoord c a a⁻¹) (c 1) v := by
    have d := (hA.differentiableAt (by simp)).hasFDerivAt
    exact congrArg (fun D : E →L[ℝ] E => D v) (d.restrictScalars ℝ).fderiv
  exact hformula.trans (congrArg (fun w : E => w-v) hcompat)

end LieCharts

end NzLean.VariationNonabelianHodgeStructure.FixedMonodromyHasInnerDerivative

end
