import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy
import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothUnitaryGroupAtlas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
Li–Sheng, Associated relatively Kähler bundles, Lemma 4.21
(lem:fib_kahler_reduction, source line 1727).

We use the principal bundle and associated vertical tangent pairs of
Lemma 4.20. The first two constructors exhibit the full input domains of
PaperGeometry.HolomorphicMonodromy and Atlas420 explicitly. In particular,
the fiber can be noncompact, and ordinary equivariant smooth product
charts supply all the principal bundle data.

A reduction is described by its subset of principal frames, its right
orbits and its smooth local sections. We derive the smooth inverse
coordinates of its principal charts from those of the original bundle.
Smoothness of a section of the quotient by a closed subgroup is expressed
by local smooth lifts.

The proof works for any compact subgroup preserving the model form, hence
in particular for the compact real form in the paper. The parent application
lem:assoc_Chern_conn still requires the construction of the associated
Chern connection and the curvature calculation.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Set TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NzLean.RelativelyKahlerFibrations.Atlas420

namespace NzLean.RelativelyKahlerFibrations.KahlerReduction421

universe u

section Domains

/-- The complete input data for the imported complex manifold structure.
The model is finite dimensional over ℂ. The carrier only needs a Hausdorff,
second countable complex manifold atlas. No compactness of the carrier is
used. -/
def complexFiber (F E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace F] [ChartedSpace E F]
    [IsManifold 𝓘(ℂ,E) ⊤ F] [T2Space F] [SecondCountableTopology F] :
    ComplexManifold.{u} where
  carrier := F
  model := E
  normModel := inferInstance
  complexModel := inferInstance
  finiteModel := inferInstance
  topology := inferInstance
  charted := inferInstance
  smoothAtlas := inferInstance
  hausdorff := inferInstance
  countableBasis := inferInstance

variable {A X V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G S P : Type*} [Group G] [TopologicalSpace G] [ChartedSpace A G]
  [TopologicalSpace S] [ChartedSpace X S]
  [TopologicalSpace P] [ChartedSpace V P]

/-- Construct Atlas420.Principal from ordinary smooth equivariant product
charts. The forward chart is p ↦ (π p,k p), with inverse ψ on U × G.
The maps are required to be smooth only on the indicated chart domains.
The torsor property and smooth local sections follow from the charts.
The action is jointly smooth on P × G. -/
def principalFromProducts (π : P → S) (r : P → G → P)
    (h1 : ∀ p, r p 1 = p)
    (hm : ∀ p g h, r (r p g) h = r p (g * h))
    (hπr : ∀ p g, π (r p g) = π p)
    (hπ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,X) ∞ π)
    (hr : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,V) 𝓘(ℝ,A)) 𝓘(ℝ,V) ∞
      (fun z : P × G => r z.1 z.2))
    (hcharts : ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
      ∃ (k : P → G) (ψ : S × G → P),
        ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ k (π ⁻¹' U) ∧
        ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,X) 𝓘(ℝ,A)) 𝓘(ℝ,V) ∞ ψ
          ((Prod.fst : S × G → S) ⁻¹' U) ∧
        (∀ p, π p ∈ U → ψ (π p, k p) = p) ∧
        (∀ t ∈ U, ∀ g : G, π (ψ (t,g)) = t ∧ k (ψ (t,g)) = g) ∧
        ∀ p, π p ∈ U → ∀ g : G, k (r p g) = k p * g) :
    Principal A X V G S P where
  base := π
  right := r
  right_one := h1
  right_mul := hm
  base_right := hπr
  torsor := by
    intro p q hpq
    obtain ⟨U, _, hp, k, ψ, _, _, hl, _, he⟩ := hcharts (π p)
    have hq : π q ∈ U := by
      rw [← hpq]
      exact hp
    let g := (k p)⁻¹ * k q
    have hprod : k p * g = k q := by
      unfold g
      rw [mul_inv_cancel_left]
    have heq : r p g = q := by
      have hrg : π (r p g) ∈ U := by
        rw [hπr]
        exact hp
      refine (hl (r p g) hrg).symm.trans ?_
      rw [hπr, he p hp g, hpq, hprod, hl q hq]
    refine ⟨g, heq, ?_⟩
    intro h hh
    have hh' : k p * h = k p * g :=
      (he p hp h).symm.trans ((congrArg k (hh.trans heq.symm)).trans (he p hp g))
    exact mul_left_cancel hh'
  smoothBase := hπ
  smoothRight := hr
  trivializations := by
    intro s
    obtain ⟨U, ho, hs, k, ψ, hk, hψ, hl, hi, he⟩ := hcharts s
    let σ : S → P := fun t => ψ (t,1)
    have hu (t : S) (ht : t ∈ U) : π (σ t) = t ∧ k (σ t) = 1 := hi t ht 1
    refine ⟨U, ho, hs, σ, ?_, fun t ht => (hu t ht).1, k, hk, ?_⟩
    · intro t ht
      have hop : IsOpen ((Prod.fst : S × G → S) ⁻¹' U) := ho.preimage continuous_fst
      have hmem : (t, (1 : G)) ∈ ((Prod.fst : S × G → S) ⁻¹' U) := ht
      have hid : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (id : S → S) t := by
        first
        | exact contMDiffAt_id
        | exact contMDiff_id t
      have hone : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,A) ∞ (fun _ : S => (1 : G)) t :=
        contMDiffAt_const
      exact ((hψ.contMDiffAt (hop.mem_nhds hmem)).comp t
        (hid.prodMk hone)).contMDiffWithinAt
    · intro p hp
      have hb := (hu (π p) hp).1
      have hz := (hu (π p) hp).2
      have ht : π (σ (π p)) ∈ U := by
        rw [hb]
        exact hp
      have hmem : π (r (σ (π p)) (k p)) ∈ U := by
        rw [hπr, hb]
        exact hp
      refine (hl _ hmem).symm.trans ?_
      rw [hπr, hb, he (σ (π p)) ht (k p), hz, one_mul]
      exact hl p hp

end Domains

section Calculus

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma smooth_congr {f g : D → E} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (he : g =ᶠ[𝓝 x] f) :
    ContDiffAt ℝ ∞ g x := by
  first
  | exact hf.congr_of_eventuallyEq he
  | exact he.contDiffAt_iff.mpr hf
  | exact (contDiffAt_congr he).mpr hf

/-- Expand a moving argument in a finite real basis to prove smoothness
of the evaluation of a family of linear functions. -/
private lemma linear_eval [FiniteDimensional ℝ E] (a : D → E → ℝ)
    (v : D → E) (x : D) (hv : ContDiffAt ℝ ∞ v x)
    (ha : ∀ b, ContDiffAt ℝ ∞ (fun t => a t b) x)
    (hl : ∀ᶠ t in 𝓝 x, (∀ b c, a t (b + c) = a t b + a t c) ∧
      ∀ (r : ℝ) b, a t (r • b) = r * a t b) :
    ContDiffAt ℝ ∞ (fun t => a t (v t)) x := by
  classical
  let b := Module.finBasis ℝ E
  let c (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (b.coord i)
  have ht (i : Fin (Module.finrank ℝ E)) :
      ContDiffAt ℝ ∞ (fun t => c i (v t) * a t (b i)) x :=
    ((c i).contDiff.contDiffAt.comp x hv).mul (ha (b i))
  have hsum (s : Finset (Fin (Module.finrank ℝ E))) :
      ContDiffAt ℝ ∞ (fun t => ∑ i ∈ s, c i (v t) * a t (b i)) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (ht i).add ih
  refine smooth_congr (hsum Finset.univ) ?_
  filter_upwards [hl] with t h
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := a t
      map_add' := h.1
      map_smul' := h.2 }
  change L (v t) = ∑ i, c i (v t) * L (b i)
  refine (congrArg L (b.sum_repr (v t)).symm).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => L.map_smul (b.repr (v t) i) (b i))

variable [NormedSpace ℂ E]

/-- The pointwise coordinate conditions in Atlas420.Kahler. -/
private def FormAt (W : E → E → E → ℝ) (z : E) : Prop :=
  (∀ v w : E, ContDiffAt ℝ ∞ (fun x => W x v w) z) ∧
  (∀ v w u : E, W z (v + w) u = W z v u + W z w u) ∧
  (∀ (r : ℝ) (v w : E), W z (r • v) w = r * W z v w) ∧
  (∀ v w : E, W z v w = -W z w v) ∧
  (∀ v w : E, W z (Complex.I • v) (Complex.I • w) = W z v w) ∧
  (∀ v : E, v ≠ 0 → 0 < W z v (Complex.I • v)) ∧
  ∀ u v w : E,
    fderiv ℝ (fun x => W x v w) z u + fderiv ℝ (fun x => W x w u) z v +
      fderiv ℝ (fun x => W x u v) z w = 0

variable [FiniteDimensional ℝ E]

private lemma joint_eval (W : E → E → E → ℝ) (f v w : D → E) {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x)
    (hw : ContDiffAt ℝ ∞ w x) (hW : ∀ᶠ z in 𝓝 (f x), FormAt W z) :
    ContDiffAt ℝ ∞ (fun t => W (f t) (v t) (w t)) x := by
  have hnear : ∀ᶠ t in 𝓝 x, FormAt W (f t) := hf.continuousAt.eventually hW
  have hs := hW.self_of_nhds
  refine linear_eval (fun t a => W (f t) a (w t)) v x hv ?_ ?_
  · intro a
    have h : ContDiffAt ℝ ∞ (fun t => W (f t) (w t) a) x := by
      have hcoeff (b : E) : ContDiffAt ℝ ∞ (fun t => W (f t) b a) x := by
        have hcomp := (hs.1 b a).comp x hf
        exact hcomp
      refine linear_eval (fun t b => W (f t) b a) w x hw hcoeff ?_
      filter_upwards [hnear] with t ht
      exact ⟨fun b c => ht.2.1 b c a, fun r b => ht.2.2.1 r b a⟩
    refine smooth_congr h.neg ?_
    filter_upwards [hnear] with t ht
    exact ht.2.2.2.1 a (w t)
  · filter_upwards [hnear] with t ht
    exact ⟨fun a b => ht.2.1 a b (w t), fun r a => ht.2.2.1 r a (w t)⟩

private lemma triple_deriv (B : E × E × E → ℝ) {f v w : E → E} {x : E}
    {L M N : E →L[ℝ] E} (hf : HasFDerivAt f L x) (hv : HasFDerivAt v M x)
    (hw : HasFDerivAt w N x) (hB : DifferentiableAt ℝ B (f x, v x, w x)) (a : E) :
    fderiv ℝ (fun t => B (f t, v t, w t)) x a =
      fderiv ℝ B (f x, v x, w x) (L a, M a, N a) := by
  have hp : HasFDerivAt (fun t => (f t, v t, w t)) (L.prod (M.prod N)) x := by
    first
    | exact hf.prodMk (hv.prodMk hw)
    | exact hf.prod (hv.prod hw)
  exact congrArg (fun l : E →L[ℝ] ℝ => l a) (hB.hasFDerivAt.comp x hp).fderiv

/-- The derivative of a two-form evaluated on two moving vectors. -/
private lemma eval_deriv (W : E → E → E → ℝ) (f v w : E → E) {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x)
    (hw : ContDiffAt ℝ ∞ w x) (hW : ∀ᶠ z in 𝓝 (f x), FormAt W z) (a : E) :
    fderiv ℝ (fun t => W (f t) (v t) (w t)) x a =
      fderiv ℝ (fun z => W z (v x) (w x)) (f x) (fderiv ℝ f x a) +
      W (f x) (fderiv ℝ v x a) (w x) + W (f x) (v x) (fderiv ℝ w x a) := by
  let B : E × E × E → ℝ := fun p => W p.1 p.2.1 p.2.2
  have hi : ContDiffAt ℝ ∞ (id : E × E × E → E × E × E) (f x, v x, w x) :=
    contDiffAt_id
  have hBs : ContDiffAt ℝ ∞ B (f x, v x, w x) :=
    joint_eval W (fun p : E × E × E => p.1) (fun p => p.2.1) (fun p => p.2.2)
      hi.fst hi.snd.fst hi.snd.snd hW
  have hB := hBs.differentiableAt (by simp)
  have hid (q : E) : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) q := by
    apply hasFDerivAt_id
  have hconst (q c : E) : HasFDerivAt (fun _ : E => c) (0 : E →L[ℝ] E) q := by
    apply hasFDerivAt_const
  have h := hW.self_of_nhds
  let L (b : E) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ({ toFun := fun u => W (f x) u b
       map_add' := fun u r => h.2.1 u r b
       map_smul' := fun r u => h.2.2.1 r u b } : E →ₗ[ℝ] ℝ)
  have h₁ (d : E) : fderiv ℝ B (f x, v x, w x) (d, 0, 0) =
      fderiv ℝ (fun z => W z (v x) (w x)) (f x) d :=
    (triple_deriv B (hid (f x)) (hconst (f x) (v x)) (hconst (f x) (w x)) hB d).symm
  have hL : fderiv ℝ (fun y => W (f x) y (w x)) (v x) = L (w x) :=
    (L (w x)).hasFDerivAt.fderiv
  have h₂ (d : E) : fderiv ℝ B (f x, v x, w x) (0, d, 0) = W (f x) d (w x) :=
    (triple_deriv B (hconst (v x) (f x)) (hid (v x)) (hconst (v x) (w x)) hB d).symm.trans
      (congrArg (fun l : E →L[ℝ] ℝ => l d) hL)
  have hR : fderiv ℝ (fun y => W (f x) (v x) y) (w x) = -L (v x) := by
    have he : (fun y => W (f x) (v x) y) = fun y => -L (v x) y :=
      funext (fun y => h.2.2.2.1 (v x) y)
    rw [he]
    exact (L (v x)).hasFDerivAt.neg.fderiv
  have h₃ (d : E) : fderiv ℝ B (f x, v x, w x) (0, 0, d) = W (f x) (v x) d :=
    (triple_deriv B (hconst (w x) (f x)) (hconst (w x) (v x)) (hid (w x)) hB d).symm.trans
      ((congrArg (fun l : E →L[ℝ] ℝ => l d) hR).trans (h.2.2.2.1 (v x) d).symm)
  refine (triple_deriv B (hf.differentiableAt (by simp)).hasFDerivAt
    (hv.differentiableAt (by simp)).hasFDerivAt
    (hw.differentiableAt (by simp)).hasFDerivAt hB a).trans ?_
  have split (r s t : E) : (r, s, t) = (r, (0 : E), (0 : E)) + (0, s, 0) + (0, 0, t) := by
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  rw [split (fderiv ℝ f x a) (fderiv ℝ v x a) (fderiv ℝ w x a),
    map_add, map_add, h₁, h₂, h₃]

/-- In the cyclic derivative of a pullback, the six terms involving
second derivatives cancel in pairs by symmetry and skewness. -/
private lemma pull_form {W T : E → E → E → ℝ} {F : E → E} {z : E}
    (hF : ContDiffAt ℝ ∞ F z) (hW : ∀ᶠ y in 𝓝 (F z), FormAt W y)
    (he : ∀ᶠ y in 𝓝 z, ∀ v w, T y v w = W (F y) (fderiv ℝ F y v) (fderiv ℝ F y w))
    (hI : ∀ v, fderiv ℝ F z (Complex.I • v) = Complex.I • fderiv ℝ F z v)
    (hinj : Function.Injective (fderiv ℝ F z)) : FormAt T z := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let J (v y : E) := fderiv ℝ F y v
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ F) z := hF.fderiv_right (by simp)
  have hJ (v : E) : ContDiffAt ℝ ∞ (J v) z := by
    have hv : ContDiffAt ℝ ∞ (fun _ : E => v) z := contDiffAt_const
    exact hD.clm_apply hv
  have dJ (v u : E) : fderiv ℝ (J v) z u = fderiv ℝ (fderiv ℝ F) z u v := by
    let ev : (E →L[ℝ] E) →L[ℝ] E := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).flip v
    have hd : HasFDerivAt (J v) (ev.comp (fderiv ℝ (fderiv ℝ F) z)) z :=
      ev.hasFDerivAt.comp z (hD.differentiableAt (by simp)).hasFDerivAt
    exact congrArg (fun l : E →L[ℝ] E => l u) hd.fderiv
  have heq (v w : E) : (fun y => T y v w) =ᶠ[𝓝 z]
      (fun y => W (F y) (J v y) (J w y)) := he.mono (fun y hy => hy v w)
  have e := he.self_of_nhds
  obtain ⟨_, ha, hm, hk, hi, hp, hc⟩ := hW.self_of_nhds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    exact smooth_congr (joint_eval W F (J v) (J w) hF (hJ v) (hJ w) hW) (heq v w)
  · intro v w u
    rw [e, e, e, map_add, ha]
  · intro r v w
    rw [e, e, map_smul, hm]
  · intro v w
    rw [e, e, hk]
  · intro v w
    rw [e, e, hI, hI, hi]
  · intro v hv
    rw [e, hI]
    exact hp _ (fun hz => hv (hinj (hz.trans (map_zero (fderiv ℝ F z)).symm)))
  · intro u v w
    have d (a b c : E) : fderiv ℝ (fun y => T y b c) z a =
        fderiv ℝ (fun y => W y (fderiv ℝ F z b) (fderiv ℝ F z c)) (F z) (fderiv ℝ F z a) +
        W (F z) (fderiv ℝ (fderiv ℝ F) z a b) (fderiv ℝ F z c) +
        W (F z) (fderiv ℝ F z b) (fderiv ℝ (fderiv ℝ F) z a c) := by
      have hd := eval_deriv W F (J b) (J c) hF (hJ b) (hJ c) hW a
      rw [dJ b a, dJ c a] at hd
      rw [(heq b c).fderiv_eq]
      exact hd
    have hsym (a b : E) : fderiv ℝ (fderiv ℝ F) z a b = fderiv ℝ (fderiv ℝ F) z b a := by
      have hs := hF.isSymmSndFDerivAt (by simp)
      first
      | exact hs.eq a b
      | exact hs a b
    rw [d u v w, d v w u, d w u v, hsym v u, hsym w u, hsym w v]
    rw [hk (fderiv ℝ F z v) (fderiv ℝ (fderiv ℝ F) z u w),
      hk (fderiv ℝ F z w) (fderiv ℝ (fderiv ℝ F) z u v),
      hk (fderiv ℝ F z u) (fderiv ℝ (fderiv ℝ F) z v w)]
    refine Eq.trans ?_ (hc (fderiv ℝ F z u) (fderiv ℝ F z v) (fderiv ℝ F z w))
    ring

end Calculus

section TangentCalculus

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M N L : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace L] [ChartedSpace E L]

private def tangent (f : M → N) (x : M) : E →L[ℂ] E :=
  mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) f x

private lemma tangent_comp {f : M → N} {g : N → L} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) g (f x)) (v : E) :
    tangent E (g ∘ f) x v = tangent E g (f x) (tangent E f x v) := by
  unfold tangent
  rw [mfderiv_comp x hg hf] <;> rfl

private lemma tangent_left {f : M → N} {g : N → M} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id) :
    Function.LeftInverse (tangent E g (f x)) (tangent E f x) := by
  intro v
  have hd : tangent E (g ∘ f) x = tangent E (id : M → M) x := by
    unfold tangent
    apply he.mfderiv_eq
  rw [← tangent_comp E hf hg v, hd]
  unfold tangent
  rw [mfderiv_id] <;> rfl

private lemma real_tower :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    IsScalarTower ℝ ℂ E := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  constructor
  intro r c v
  rw [Algebra.smul_def r c]
  exact mul_smul (algebraMap ℝ ℂ r) c v

private lemma real_smooth {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f x) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E := real_tower E
  change ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x
  rw [contMDiffAt_iff] at hf ⊢
  refine ⟨hf.1, ?_⟩
  exact hf.2.restrict_scalars ℝ

private lemma real_tangent {f : E → E} {x : E}
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f x) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    ∀ v : E, fderiv ℝ f x v = tangent E f x v := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E := real_tower E
  have hc : HasFDerivAt f (tangent E f x) x := by
    exact hasMFDerivAt_iff_hasFDerivAt.mp hf.hasMFDerivAt
  have hr : HasFDerivAt f ((tangent E f x).restrictScalars ℝ) x :=
    hc.restrictScalars ℝ
  exact fun v => congrArg (fun l : E →L[ℝ] E => l v) hr.fderiv

end TangentCalculus

section Geometry

variable (Y : ComplexManifold.{u})

private lemma real_finite :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    FiniteDimensional ℝ Y.model := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : IsScalarTower ℝ ℂ Y.model := real_tower Y.model
  exact FiniteDimensional.trans ℝ ℂ Y.model

private lemma chart_smooth (b : Y.carrier) {y : Y.carrier}
    (hy : y ∈ (chartAt Y.model b).source) :
    ContMDiffAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) ∞ (chartAt Y.model b) y := by
  have h : ContMDiffOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) ∞ (chartAt Y.model b)
      (chartAt Y.model b).source := by
    apply contMDiffOn_chart
  exact h.contMDiffAt ((chartAt Y.model b).open_source.mem_nhds hy)

private lemma chart_inv_smooth (b : Y.carrier) {z : Y.model}
    (hz : z ∈ (chartAt Y.model b).target) :
    ContMDiffAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) ∞ (chartAt Y.model b).symm z := by
  have h : ContMDiffOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) ∞ (chartAt Y.model b).symm
      (chartAt Y.model b).target := by
    apply contMDiffOn_chart_symm
  exact h.contMDiffAt ((chartAt Y.model b).open_target.mem_nhds hz)

private lemma inverse_after_chart (b : Y.carrier) {y : Y.carrier}
    (hy : y ∈ (chartAt Y.model b).source) :
    Function.LeftInverse
      (tangent Y.model (chartAt Y.model b).symm ((chartAt Y.model b) y))
      (tangent Y.model (chartAt Y.model b) y) := by
  let e := chartAt Y.model b
  refine tangent_left Y.model ((chart_smooth Y b hy).mdifferentiableAt (by simp))
    ((chart_inv_smooth Y b (e.map_source hy)).mdifferentiableAt (by simp)) ?_
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  exact e.left_inv hz

private lemma chart_after_inverse (b : Y.carrier) {z : Y.model}
    (hz : z ∈ (chartAt Y.model b).target) :
    Function.LeftInverse
      (tangent Y.model (chartAt Y.model b) ((chartAt Y.model b).symm z))
      (tangent Y.model (chartAt Y.model b).symm z) := by
  let e := chartAt Y.model b
  refine tangent_left Y.model ((chart_inv_smooth Y b hz).mdifferentiableAt (by simp))
    ((chart_smooth Y b (e.map_target hz)).mdifferentiableAt (by simp)) ?_
  filter_upwards [e.open_target.mem_nhds hz] with y hy
  exact e.right_inv hy

private def makePair (y : Y.carrier) (v w : Y.model) : Directions Y := ⟨y, v, w⟩

private def fromChart (b : Y.carrier) (z v w : Y.model) : Directions Y :=
  let e := (chartAt Y.model b).symm
  makePair Y (e z) (tangent Y.model e z v) (tangent Y.model e z w)

private lemma from_chart_pair (b : Y.carrier) (t : Directions Y)
    (ht : t.1 ∈ (chartAt Y.model b).source) :
    fromChart Y b (chartPair Y b t).1 (chartPair Y b t).2.1 (chartPair Y b t).2.2 = t := by
  rcases t with ⟨y, v, w⟩
  let e := chartAt Y.model b
  change y ∈ e.source at ht
  have hi := inverse_after_chart Y b ht
  change makePair Y (e.symm (e y))
    (tangent Y.model e.symm (e y) (tangent Y.model e y v))
    (tangent Y.model e.symm (e y) (tangent Y.model e y w)) = makePair Y y v w
  rw [hi v, hi w, e.left_inv ht]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace A G]
  [MulAction G Y.carrier]

/-- The action on two tangent vectors at the same point of the fiber. -/
def actPair (g : G) (t : Directions Y) : Directions Y :=
  push Y (fun y => g • y) t

private lemma act_one (t : Directions Y) : actPair Y (1 : G) t = t := by
  have he : (fun y : Y.carrier => (1 : G) • y) = id := funext (fun y => one_smul G y)
  unfold actPair
  rw [he]
  unfold push
  rw [mfderiv_id]
  rfl

private lemma act_mul (a : ByAutomorphisms A G Y) (g h : G) (t : Directions Y) :
    actPair Y (g * h) t = actPair Y g (actPair Y h t) := by
  have he : (fun y : Y.carrier => (g * h) • y) =
      (fun y : Y.carrier => g • y) ∘ (fun y : Y.carrier => h • y) :=
    funext (fun y => mul_smul g h y)
  unfold actPair
  rw [he]
  unfold push
  rw [mfderiv_comp t.1 (a.2 g _) (a.2 h _)]
  rfl

/-- The subgroup fixing the form under pullback. The theorem below
also identifies it using the inverse-pullback action of the paper. -/
def isometries (a : ByAutomorphisms A G Y) (w : Directions Y → ℝ) : Subgroup G where
  carrier := {g | ∀ t, w (actPair Y g t) = w t}
  one_mem' := by
    intro t
    exact congrArg w (act_one Y (G := G) t)
  mul_mem' := by
    intro g h hg hh t
    exact (congrArg w (act_mul Y a g h t)).trans ((hg _).trans (hh t))
  inv_mem' := by
    intro g hg t
    have he : w (actPair Y g (actPair Y g⁻¹ t)) = w (actPair Y g⁻¹ t) := hg _
    rw [← act_mul Y a, mul_inv_cancel, act_one] at he
    exact he.symm

private def localAction (b c : Y.carrier) (g : G) (z : Y.model) : Y.model :=
  (chartAt Y.model c) (g • (chartAt Y.model b).symm z)

/-- The chain rule in holomorphic charts identifies the coordinate
pullback. The inverse action gives injectivity of its differential. -/
private lemma coordinate_law (a : ByAutomorphisms A G Y) (w : Directions Y → ℝ)
    (b c : Y.carrier) (g : G) (z : Y.model)
    (hz : z ∈ (chartAt Y.model b).target)
    (hc : g • (chartAt Y.model b).symm z ∈ (chartAt Y.model c).source) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    let F := localAction Y b c g
    (∀ u v, coefficient Y (fun t => w (actPair Y g t)) b z u v =
      coefficient Y w c (F z) (fderiv ℝ F z u) (fderiv ℝ F z v)) ∧
    (∀ u, fderiv ℝ F z (Complex.I • u) = Complex.I • fderiv ℝ F z u) ∧
    Function.Injective (fderiv ℝ F z) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  let e := chartAt Y.model b
  let k := chartAt Y.model c
  let y := e.symm z
  let m : Y.carrier → Y.carrier := fun q => g • q
  let F := localAction Y b c g
  have hm : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) m y := a.2 g y
  have hin := (chart_inv_smooth Y b hz).mdifferentiableAt (by simp)
  have hout := (chart_smooth Y c hc).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (m ∘ e.symm) z := hm.comp z hin
  have hF : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) F z := hout.comp z ht
  have hh : ∀ u : Y.model, fderiv ℝ F z u = tangent Y.model F z u :=
    real_tangent Y.model hF
  have hd (u : Y.model) : fderiv ℝ F z u = tangent Y.model k (m y)
      (tangent Y.model m y (tangent Y.model e.symm z u)) := by
    rw [hh]
    exact (tangent_comp Y.model ht hout u).trans
      (congrArg (fun v => tangent Y.model k (m y) v) (tangent_comp Y.model hin hm u))
  have hi := inverse_after_chart Y c hc
  have hback (u : Y.model) : tangent Y.model k.symm (F z) (fderiv ℝ F z u) =
      tangent Y.model m y (tangent Y.model e.symm z u) := by
    rw [hd]
    exact hi _
  have hmi : Function.LeftInverse
      (tangent Y.model (fun q : Y.carrier => g⁻¹ • q) (m y)) (tangent Y.model m y) := by
    refine tangent_left Y.model hm (a.2 g⁻¹ (m y)) ?_
    exact Filter.Eventually.of_forall (fun q => inv_smul_smul g q)
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    change w (makePair Y (m y)
      (tangent Y.model m y (tangent Y.model e.symm z u))
      (tangent Y.model m y (tangent Y.model e.symm z v))) =
      w (makePair Y (k.symm (k (m y)))
        (tangent Y.model k.symm (F z) (fderiv ℝ F z u))
        (tangent Y.model k.symm (F z) (fderiv ℝ F z v)))
    have hky : k.symm (k (m y)) = m y := k.left_inv hc
    rw [hback u, hback v, hky]
  · intro u
    rw [hh, hh, map_smul]
  · intro u v huv
    exact (chart_after_inverse Y b hz).injective
      (hmi.injective (hi.injective ((hd u).symm.trans (huv.trans (hd v)))))

private lemma moving_point (a : ByAutomorphisms A G Y)
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g : D → G} {x : D} (hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ g x)
    (b : Y.carrier) (z : D → Y.model) (hx : z x ∈ (chartAt Y.model b).target) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ContDiffAt ℝ ∞ z x → ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,Y.model) ∞
      (fun t => g t • (chartAt Y.model b).symm (z t)) x := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  refine fun hz => ?_
  have h₁ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,Y.model) ∞ z x := contMDiffAt_iff_contDiffAt.mpr hz
  have h₂ : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞
      (chartAt Y.model b).symm (z x) := real_smooth Y.model (chart_inv_smooth Y b hx)
  exact (a.1 (g x, (chartAt Y.model b).symm (z x))).comp x (hg.prodMk (h₂.comp x h₁))

private lemma kahler_action (a : ByAutomorphisms A G Y) (w : Directions Y → ℝ)
    (hw : Kahler Y w) (g : G) : Kahler Y (fun t => w (actPair Y g t)) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : FiniteDimensional ℝ Y.model := real_finite Y
  change ∀ (b : Y.carrier) (z : Y.model), z ∈ (chartAt Y.model b).target →
    FormAt (coefficient Y (fun t => w (actPair Y g t)) b) z
  intro b z hz
  let e := chartAt Y.model b
  let c := g • e.symm z
  let k := chartAt Y.model c
  let F := localAction Y b c g
  have hc : c ∈ k.source := mem_chart_source Y.model c
  have hg : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,A) ∞ (fun _ : Y.model => g) z :=
    contMDiffAt_const
  have hpt : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞
      (fun u : Y.model => g • e.symm u) z := moving_point Y a hg b id hz contDiffAt_id
  have hco : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ k c :=
    real_smooth Y.model (chart_smooth Y c hc)
  have hF : ContDiffAt ℝ ∞ F z := contMDiffAt_iff_contDiffAt.mp (hco.comp z hpt)
  have hW : ∀ᶠ y in 𝓝 (F z), FormAt (coefficient Y w c) y := by
    have htarget : F z ∈ k.target := k.map_source hc
    filter_upwards [k.open_target.mem_nhds htarget] with y hy
    exact hw c y hy
  have hd := coordinate_law Y a w b c g z hz hc
  refine pull_form hF hW ?_ hd.2.1 hd.2.2
  have hn : ∀ᶠ y in 𝓝 c, y ∈ k.source := k.open_source.mem_nhds hc
  filter_upwards [e.open_target.mem_nhds hz, hpt.continuousAt.eventually hn] with t ht htc
  exact (coordinate_law Y a w b c g t ht htc).1

/-- Evaluate the form along a varying group element and a varying tangent
pair. The fiber derivative comes from the joint action in coordinates. -/
private lemma moving_eval (a : ByAutomorphisms A G Y) (w : Directions Y → ℝ)
    (hw : Kahler Y w) {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g : D → G} {x : D} (hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ g x)
    (p : D → Directions Y) (hp : ContinuousAt (fun t => (p t).1) x) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    (∀ b : Y.carrier, (p x).1 ∈ (chartAt Y.model b).source →
      ContDiffAt ℝ ∞ (fun t => chartPair Y b (p t)) x) →
    ContDiffAt ℝ ∞ (fun t => w (actPair Y (g t) (p t))) x := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : FiniteDimensional ℝ Y.model := real_finite Y
  refine fun hplot => ?_
  let b := (p x).1
  let e := chartAt Y.model b
  let z (t : D) := (chartPair Y b (p t)).1
  let v (t : D) := (chartPair Y b (p t)).2.1
  let u (t : D) := (chartPair Y b (p t)).2.2
  have hb : (p x).1 ∈ e.source := mem_chart_source Y.model b
  have hpair := hplot b hb
  have hz : ContDiffAt ℝ ∞ z x := hpair.fst
  have hv : ContDiffAt ℝ ∞ v x := hpair.snd.fst
  have hu : ContDiffAt ℝ ∞ u x := hpair.snd.snd
  have hzt : z x ∈ e.target := e.map_source hb
  let c := g x • e.symm (z x)
  let k := chartAt Y.model c
  let F (t : D) := localAction Y b c (g t)
  have hc : c ∈ k.source := mem_chart_source Y.model c
  have hco : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ k c :=
    real_smooth Y.model (chart_smooth Y c hc)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (x, z x) := by
    have hi : ContDiffAt ℝ ∞ (id : D × Y.model → D × Y.model) (x, z x) := contDiffAt_id
    have hfst : ContMDiffAt 𝓘(ℝ,D × Y.model) 𝓘(ℝ,D) ∞
        (fun q : D × Y.model => q.1) (x, z x) := contMDiffAt_iff_contDiffAt.mpr hi.fst
    have hg' : ContMDiffAt 𝓘(ℝ,D × Y.model) 𝓘(ℝ,A) ∞
        (fun q : D × Y.model => g q.1) (x, z x) := hg.comp (x, z x) hfst
    have hpt : ContMDiffAt 𝓘(ℝ,D × Y.model) 𝓘(ℝ,Y.model) ∞
        (fun q : D × Y.model => g q.1 • e.symm q.2) (x, z x) :=
      moving_point Y a hg' b (fun q => q.2) hzt hi.snd
    exact contMDiffAt_iff_contDiffAt.mp (hco.comp (x, z x) hpt)
  have hgraph : ContDiffAt ℝ ∞ (fun t : D => (t, z t)) x :=
    contDiffAt_id.prodMk hz
  have hbase : ContDiffAt ℝ ∞ (fun t => F t (z t)) x := by
    have hcomp := hF.comp x hgraph
    exact hcomp
  have hder : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (F t) (z t)) x :=
    hF.fderiv hz (by simp)
  have hW : ∀ᶠ y in 𝓝 (F x (z x)), FormAt (coefficient Y w c) y := by
    have htarget : F x (z x) ∈ k.target := k.map_source hc
    filter_upwards [k.open_target.mem_nhds htarget] with y hy
    exact hw c y hy
  have hs := joint_eval (coefficient Y w c) (fun t => F t (z t))
    (fun t => fderiv ℝ (F t) (z t) (v t)) (fun t => fderiv ℝ (F t) (z t) (u t))
    hbase (hder.clm_apply hv) (hder.clm_apply hu) hW
  have hpt : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,Y.model) ∞
      (fun t => g t • e.symm (z t)) x := moving_point Y a hg b z hzt hz
  have hn : ∀ᶠ y in 𝓝 c, y ∈ k.source := k.open_source.mem_nhds hc
  have hn' : ∀ᶠ y in 𝓝 (p x).1, y ∈ e.source := e.open_source.mem_nhds hb
  refine smooth_congr hs ?_
  filter_upwards [hp.eventually hn', hpt.continuousAt.eventually hn] with t ht htc
  have hzt' : z t ∈ e.target := e.map_source ht
  have he : fromChart Y b (z t) (v t) (u t) = p t := from_chart_pair Y b (p t) ht
  exact (congrArg (fun q => w (actPair Y (g t) q)) he.symm).trans
    ((coordinate_law Y a w b c (g t) (z t) hzt' htc).1 (v t) (u t))

private lemma isometries_closed [LieGroup 𝓘(ℝ,A) ∞ G]
    (a : ByAutomorphisms A G Y) (w : Directions Y → ℝ) (hw : Kahler Y w) :
    IsClosed (isometries Y a w : Set G) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  have hcont (t : Directions Y) : Continuous (fun g : G => w (actPair Y g t)) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    let e := chartAt A g
    have hg : g ∈ e.source := mem_chart_source A g
    have hchart : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ e.symm e.target := by
      apply contMDiffOn_chart_symm
    have hi := hchart.contMDiffAt (e.open_target.mem_nhds (e.map_source hg))
    have hs : ContDiffAt ℝ ∞ (fun z => w (actPair Y (e.symm z) t)) (e g) :=
      moving_eval Y a w hw hi (fun _ => t) continuousAt_const (fun _ _ => contDiffAt_const)
    have hcomp : ContinuousAt (fun q => w (actPair Y (e.symm (e q)) t)) g :=
      hs.continuousAt.comp (e.continuousAt hg)
    have he : (fun q : G => w (actPair Y q t)) =ᶠ[𝓝 g]
        (fun q => w (actPair Y (e.symm (e q)) t)) := by
      filter_upwards [e.open_source.mem_nhds hg] with q hq
      rw [e.left_inv hq]
    exact (continuousAt_congr he).mpr hcomp
  have he : (isometries Y a w : Set G) = ⋂ t, {g : G | w (actPair Y g t) = w t} := by
    apply Set.ext
    intro g
    rw [Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter (fun t => isClosed_eq (hcont t) continuous_const)

end Geometry

section PrincipalBundles

variable {A X V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G S P : Type*} [Group G] [TopologicalSpace G] [ChartedSpace A G]
  [TopologicalSpace S] [ChartedSpace X S] [TopologicalSpace P] [ChartedSpace V P]
  (B : Principal A X V G S P)

/-- The local-section description of an embedded principal subbundle
for a closed subgroup. The orbit condition holds at every frame in R. -/
def Reduction (L : Subgroup G) (R : Set P) : Prop :=
  IsClosed (L : Set G) ∧
  (∀ p ∈ R, ∀ g : G, B.right p g ∈ R ↔ g ∈ L) ∧
  ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
    ∃ σ : S → P, ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ σ U ∧
      ∀ t ∈ U, B.base (σ t) = t ∧ σ t ∈ R

/-- In smooth ambient principal coordinates the subbundle is the product
of the base open set with the subgroup. The inverse coordinate map is
(t,g) ↦ B.right (σ t) g, smooth by the joint action B.smoothRight. -/
def AdaptedCharts (L : Subgroup G) (R : Set P) : Prop :=
  ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
    ∃ σ : S → P, ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ σ U ∧
      (∀ t ∈ U, B.base (σ t) = t ∧ σ t ∈ R) ∧
      ∃ k : P → G, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ k (B.base ⁻¹' U) ∧
        ∀ p, B.base p ∈ U → B.right (σ (B.base p)) (k p) = p ∧ (p ∈ R ↔ k p ∈ L)

private lemma right_unique {p q : P} {g h : G}
    (hg : B.right p g = q) (hh : B.right p h = q) : g = h := by
  have hb : B.base p = B.base q :=
    (B.base_right p g).symm.trans (congrArg B.base hg)
  obtain ⟨_, _, hu⟩ := B.torsor p q hb
  exact (hu g hg).trans (hu h hh).symm

private lemma frame_exists {L : Subgroup G} {R : Set P} (hR : Reduction B L R) (s : S) :
    ∃ p : P, B.base p = s ∧ p ∈ R := by
  obtain ⟨_, _, hs, σ, _, hσ⟩ := hR.2.2 s
  exact ⟨σ s, hσ s hs⟩

theorem reduction_torsor {L : Subgroup G} {R : Set P} (hR : Reduction B L R) :
    ∀ p ∈ R, ∀ q ∈ R, B.base p = B.base q → ∃! g : L, B.right p g.val = q := by
  intro p hp q hq hb
  obtain ⟨g, hg, _⟩ := B.torsor p q hb
  have hgl : g ∈ L := (hR.2.1 p hp g).mp (by rw [hg]; exact hq)
  refine ⟨⟨g, hgl⟩, hg, ?_⟩
  intro k hk
  exact Subtype.ext (right_unique B hk hg)

/-- If τ is an original principal frame with coordinate k, the coordinate
relative to σ is k(σ(π(p)))⁻¹ k(p). This supplies the smooth moving group
element used to prove smoothness of the induced metric. -/
theorem adapted_charts [LieGroup 𝓘(ℝ,A) ∞ G]
    {L : Subgroup G} {R : Set P} (hR : Reduction B L R) : AdaptedCharts B L R := by
  intro s
  obtain ⟨U, hU, hsU, σ, hσ, hσR⟩ := hR.2.2 s
  obtain ⟨W, hW, hsW, τ, _, _, k, hk, hkτ⟩ := B.trivializations s
  let γ (p : P) := (k (σ (B.base p)))⁻¹ * k p
  refine ⟨U ∩ W, hU.inter hW, ⟨hsU, hsW⟩, σ, hσ.mono inter_subset_left,
    fun t ht => hσR t ht.1, γ, ?_, ?_⟩
  · intro p hp
    have hb := (hσR (B.base p) hp.1).1
    have hop : IsOpen (B.base ⁻¹' W) := hW.preimage B.smoothBase.continuous
    have hpW : p ∈ B.base ⁻¹' W := hp.2
    have hqW : σ (B.base p) ∈ B.base ⁻¹' W := by
      change B.base (σ (B.base p)) ∈ W
      rw [hb]
      exact hp.2
    have h₁ := (hσ.contMDiffAt (hU.mem_nhds hp.1)).comp p (B.smoothBase p)
    have h₂ := (hk.contMDiffAt (hop.mem_nhds hqW)).comp p h₁
    have h₃ := hk.contMDiffAt (hop.mem_nhds hpW)
    exact (h₂.inv.mul h₃).contMDiffWithinAt
  · intro p hp
    have hb := (hσR (B.base p) hp.1).1
    have hq : B.base (σ (B.base p)) ∈ W := by
      rw [hb]
      exact hp.2
    have he := hkτ (σ (B.base p)) hq
    rw [hb] at he
    have hc : B.right (σ (B.base p)) (γ p) = p := by
      refine (congrArg (fun q => B.right q (γ p)) he.symm).trans ?_
      change B.right (B.right (τ (B.base p)) (k (σ (B.base p))))
        ((k (σ (B.base p)))⁻¹ * k p) = p
      rw [B.right_mul, mul_inv_cancel_left]
      exact hkτ p hp.2
    have hr := hR.2.1 _ (hσR _ hp.1).2 (γ p)
    rw [hc] at hr
    exact ⟨hc, hr⟩

/-- Right K-orbits in the actual subspace Q of P. This construction also
applies to subgroups which are not normal. -/
def rightClasses (Q : Set P) (K : Subgroup G) : Setoid Q where
  r p q := ∃ k : G, k ∈ K ∧ B.right p.val k = q.val
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨1, K.one_mem, B.right_one p.val⟩
    · intro p q h
      obtain ⟨g, hg, he⟩ := h
      refine ⟨g⁻¹, K.inv_mem hg, ?_⟩
      rw [← he, B.right_mul, mul_inv_cancel, B.right_one]
    · intro p q r h h'
      obtain ⟨g, hg, he⟩ := h
      obtain ⟨k, hk, he'⟩ := h'
      refine ⟨g * k, K.mul_mem hg hk, ?_⟩
      rw [← B.right_mul, he, he']

abbrev QuotientBundle (Q : Set P) (K : Subgroup G) := Quotient (rightClasses B Q K)

def orbitClass (Q : Set P) (K : Subgroup G) (p : P) (hp : p ∈ Q) :
    QuotientBundle B Q K := Quotient.mk (rightClasses B Q K) ⟨p, hp⟩

def quotientProjection (Q : Set P) (K : Subgroup G) : QuotientBundle B Q K → S :=
  Quotient.lift (fun p : Q => B.base p.val) (by
    intro p q h
    obtain ⟨g, _, he⟩ := h
    exact (B.base_right p.val g).symm.trans (congrArg B.base he))

private lemma orbit_eq (Q : Set P) (K : Subgroup G) {p q : P} (hp : p ∈ Q) (hq : q ∈ Q) :
    orbitClass B Q K p hp = orbitClass B Q K q hq ↔ ∃ g : G, g ∈ K ∧ B.right p g = q := by
  change Quotient.mk (rightClasses B Q K) ⟨p, hp⟩ =
    Quotient.mk (rightClasses B Q K) ⟨q, hq⟩ ↔
    (rightClasses B Q K).r ⟨p, hp⟩ ⟨q, hq⟩
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- A section of Q/K with local smooth lifts to Q in the ambient bundle. -/
def SmoothSection (Q : Set P) (K : Subgroup G) (f : S → QuotientBundle B Q K) : Prop :=
  (∀ s, quotientProjection B Q K (f s) = s) ∧
  ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
    ∃ σ : S → P, ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ σ U ∧
      ∀ t ∈ U, ∃ h : σ t ∈ Q, orbitClass B Q K (σ t) h = f t

/-- A reduction gives its orbit in each fiber. Conversely, take the
full inverse image of the section under the orbit map. -/
private theorem section_criterion (Q : Set P) (K : Subgroup G)
    (hK : IsClosed (K : Set G))
    (hsat : ∀ p ∈ Q, ∀ k ∈ K, B.right p k ∈ Q) :
    (∃ R : Set P, Reduction B K R ∧ R ⊆ Q) ↔
      ∃ f : S → QuotientBundle B Q K, SmoothSection B Q K f := by
  constructor
  · rintro ⟨R, hR, hsub⟩
    let p (s : S) := Classical.choose (frame_exists B hR s)
    have hp (s : S) : B.base (p s) = s ∧ p s ∈ R :=
      Classical.choose_spec (frame_exists B hR s)
    let f (s : S) := orbitClass B Q K (p s) (hsub (hp s).2)
    refine ⟨f, fun s => (hp s).1, ?_⟩
    intro s
    obtain ⟨U, ho, hs, σ, hσ, hσR⟩ := hR.2.2 s
    refine ⟨U, ho, hs, σ, hσ, ?_⟩
    intro t ht
    obtain ⟨hb, hr⟩ := hσR t ht
    refine ⟨hsub hr, (orbit_eq B Q K (hsub hr) (hsub (hp t).2)).mpr ?_⟩
    obtain ⟨g, hg, _⟩ := B.torsor (σ t) (p t) (hb.trans (hp t).1.symm)
    refine ⟨g, (hR.2.1 _ hr g).mp ?_, hg⟩
    rw [hg]
    exact (hp t).2
  · rintro ⟨f, hf⟩
    let R : Set P := {p | ∃ hp : p ∈ Q, orbitClass B Q K p hp = f (B.base p)}
    have hsub : R ⊆ Q := by
      rintro p ⟨hp, _⟩
      exact hp
    refine ⟨R, ⟨hK, ?_, ?_⟩, hsub⟩
    · intro p hp g
      obtain ⟨hpQ, he⟩ := hp
      constructor
      · rintro ⟨hqQ, he'⟩
        have hsame : orbitClass B Q K p hpQ = orbitClass B Q K (B.right p g) hqQ :=
          he.trans ((congrArg f (B.base_right p g).symm).trans he'.symm)
        obtain ⟨k, hk, hkg⟩ := (orbit_eq B Q K hpQ hqQ).mp hsame
        have h : k = g := right_unique B hkg rfl
        exact h ▸ hk
      · intro hg
        have hqQ := hsat p hpQ g hg
        have hsame := (orbit_eq B Q K hpQ hqQ).mpr ⟨g, hg, rfl⟩
        exact ⟨hqQ, hsame.symm.trans (he.trans (congrArg f (B.base_right p g).symm))⟩
    · intro s
      obtain ⟨U, ho, hs, σ, hσ, hl⟩ := hf.2 s
      refine ⟨U, ho, hs, σ, hσ, ?_⟩
      intro t ht
      obtain ⟨hp, he⟩ := hl t ht
      have hb : B.base (σ t) = t :=
        (congrArg (quotientProjection B Q K) he).trans (hf.1 t)
      exact ⟨hb, hp, he.trans (congrArg f hb.symm)⟩

variable (Y : ComplexManifold.{u}) [MulAction G Y.carrier]

private lemma pull_translate (w : VerticalPairs B Y → ℝ) (p : P) (g : G) :
    pull B Y w (B.right p g) = fun t => pull B Y w p (actPair Y g t) := by
  funext t
  unfold pull
  apply congrArg w
  apply Quot.sound
  exact ⟨p, g, t, rfl, rfl⟩

private lemma metrics_agree {K : Subgroup G} {R : Set P} (hR : Reduction B K R)
    (w w' : VerticalPairs B Y → ℝ)
    (he : ∀ p ∈ R, pull B Y w p = pull B Y w' p) : w = w' := by
  have hpull (p : P) : pull B Y w p = pull B Y w' p := by
    obtain ⟨q, hb, hq⟩ := frame_exists B hR (B.base p)
    obtain ⟨g, hg, _⟩ := B.torsor q p hb
    rw [← hg, pull_translate B Y w q g, pull_translate B Y w' q g, he q hq]
  funext z
  refine @Quot.ind (P × Directions Y) (PairRel B Y)
    (fun u => w u = w' u) ?_ z
  rintro ⟨p, t⟩
  exact congrFun (hpull p) t

/-- For p = qg with q in the reduction, the evaluation in frame p is
the evaluation of the model form on the tangent pair translated by g.
Changing q multiplies g on the left by an isometry. -/
private lemma descend (a : ByAutomorphisms A G Y) (wY : Directions Y → ℝ)
    {K : Subgroup G} (pres : K ≤ isometries Y a wY)
    {R : Set P} (hR : Reduction B K R) :
    ∃ w : VerticalPairs B Y → ℝ, ∀ p ∈ R, pull B Y w p = wY := by
  have hex (p : P) : ∃ r : P × G, r.1 ∈ R ∧ B.right r.1 r.2 = p := by
    obtain ⟨q, hb, hq⟩ := frame_exists B hR (B.base p)
    obtain ⟨g, hg, _⟩ := B.torsor q p hb
    exact ⟨(q, g), hq, hg⟩
  let r (p : P) := Classical.choose (hex p)
  have hr (p : P) : (r p).1 ∈ R ∧ B.right (r p).1 (r p).2 = p :=
    Classical.choose_spec (hex p)
  let F (p : P) (t : Directions Y) := wY (actPair Y (r p).2 t)
  have well (q : P) (hq : q ∈ R) (g : G) (t : Directions Y) :
      F (B.right q g) t = wY (actPair Y g t) := by
    let p := B.right q g
    have hb : B.base (r p).1 = B.base q :=
      ((B.base_right (r p).1 (r p).2).symm.trans (congrArg B.base (hr p).2)).trans
        (B.base_right q g)
    obtain ⟨k, hk, _⟩ := B.torsor (r p).1 q hb
    have hkK : k ∈ K := (hR.2.1 _ (hr p).1 k).mp (by rw [hk]; exact hq)
    have hfix : ∀ v, wY (actPair Y k v) = wY v := pres hkK
    have he : (r p).2 = k * g := by
      refine right_unique B (hr p).2 ?_
      rw [← B.right_mul, hk]
    change wY (actPair Y (r p).2 t) = wY (actPair Y g t)
    rw [he, act_mul Y a, hfix]
  have law (p : P) (g : G) (t : Directions Y) :
      F (B.right p g) t = F p (actPair Y g t) := by
    calc
      F (B.right p g) t = F (B.right (r p).1 ((r p).2 * g)) t := by
        rw [← B.right_mul, (hr p).2]
      _ = wY (actPair Y ((r p).2 * g) t) := well _ (hr p).1 _ _
      _ = F p (actPair Y g t) := congrArg wY (act_mul Y a (r p).2 g t)
  let f : P × Directions Y → ℝ := fun z => F z.1 z.2
  have hrel : ∀ x y, PairRel B Y x y → f x = f y := by
    rintro x y ⟨p, g, t, rfl, rfl⟩
    exact law p g t
  refine ⟨Quot.lift f hrel, ?_⟩
  intro p hp
  funext t
  change F p t = wY t
  have h := well p hp (1 : G) t
  rw [B.right_one, act_one] at h
  exact h

/-- The descended fiberwise form is characterized by its pullback in
every frame of the reduction. -/
def induced (a : ByAutomorphisms A G Y) (wY : Directions Y → ℝ)
    {K : Subgroup G} (pres : K ≤ isometries Y a wY)
    {R : Set P} (hR : Reduction B K R) : VerticalPairs B Y → ℝ :=
  Classical.choose (descend B Y a wY pres hR)

theorem induced_pull (a : ByAutomorphisms A G Y) (wY : Directions Y → ℝ)
    {K : Subgroup G} (pres : K ≤ isometries Y a wY)
    {R : Set P} (hR : Reduction B K R) :
    ∀ p ∈ R, pull B Y (induced B Y a wY pres hR) p = wY :=
  Classical.choose_spec (descend B Y a wY pres hR)

private lemma smooth_of_pulls [LieGroup 𝓘(ℝ,A) ∞ G]
    (a : ByAutomorphisms A G Y) (wY : Directions Y → ℝ) (hwY : Kahler Y wY)
    {K : Subgroup G} {R : Set P} (hR : Reduction B K R)
    (w : VerticalPairs B Y → ℝ) (hn : ∀ p ∈ R, pull B Y w p = wY) :
    SmoothFiberKahler B Y w := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  have local_formula (s : S) : ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
      ∃ k : P → G, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ k (B.base ⁻¹' U) ∧
        ∀ p, B.base p ∈ U → pull B Y w p = fun t => wY (actPair Y (k p) t) := by
    obtain ⟨U, ho, hs, σ, _, hσ, k, hk, hc⟩ := adapted_charts B hR s
    refine ⟨U, ho, hs, k, hk, ?_⟩
    intro p hp
    have he := pull_translate B Y w (σ (B.base p)) (k p)
    rw [(hc p hp).1, hn _ (hσ _ hp).2] at he
    exact he
  constructor
  · intro p
    obtain ⟨_, _, hp, k, _, he⟩ := local_formula (B.base p)
    rw [he p hp]
    exact kahler_action Y a wY hwY (k p)
  · intro D _ _ _ p v x hp hv hplot
    obtain ⟨U, ho, hs, k, hk, he⟩ := local_formula (B.base (p x))
    have hop : IsOpen (B.base ⁻¹' U) := ho.preimage B.smoothBase.continuous
    have hmem : p x ∈ B.base ⁻¹' U := hs
    have hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ (fun t => k (p t)) x :=
      (hk.contMDiffAt (hop.mem_nhds hmem)).comp x hp
    have hsmooth := moving_eval Y a wY hwY hg v hv hplot
    have hnear : ∀ᶠ q in 𝓝 (p x), q ∈ B.base ⁻¹' U := hop.mem_nhds hmem
    refine smooth_congr hsmooth ?_
    filter_upwards [hp.continuousAt.eventually hnear] with t ht
    exact congrFun (he (p t) ht) (v t)

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
  [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ,A) ∞ G]
  [IsManifold 𝓘(ℝ,X) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ P]

/-- Li–Sheng, Lemma 4.21. The forward implication constructs the unique
normalized smooth modeled fiberwise Kähler form. In the converse Q is
exactly P_H. Its closed structure group, adapted charts and fiber torsors
exhibit the principal reduction. The final equivalence concerns the actual
orbit quotient Q/K. The input domains are exhibited by complexFiber and
principalFromProducts above. -/
theorem fiberwiseKahlerReduction
    (a : ByAutomorphisms A G Y) (wY : Directions Y → ℝ) (hwY : Kahler Y wY)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (pres : K ≤ isometries Y a wY) :
    (∀ (R : Set P) (r : Reduction B K R),
      let w := induced B Y a wY pres r
      (∀ p ∈ R, pull B Y w p = wY) ∧ SmoothFiberKahler B Y w ∧
      Modeled B Y wY w ∧
      ∀ w' : VerticalPairs B Y → ℝ, (∀ p ∈ R, pull B Y w' p = wY) → w' = w) ∧
    (∀ w : VerticalPairs B Y → ℝ, SmoothFiberKahler B Y w → Modeled B Y wY w →
      let H := isometries Y a wY
      let Q : Set P := {p | pull B Y w p = wY}
      (H : Set G) = {g : G | ∀ t, wY (actPair Y g⁻¹ t) = wY t} ∧
      Reduction B H Q ∧ AdaptedCharts B H Q ∧
      (∀ p ∈ Q, ∀ q ∈ Q, B.base p = B.base q → ∃! g : H, B.right p g.val = q) ∧
      (∀ (R : Set P) (r : Reduction B K R), induced B Y a wY pres r = w ↔ R ⊆ Q) ∧
      ((∃ (R : Set P) (r : Reduction B K R), induced B Y a wY pres r = w) ↔
        ∃ f : S → QuotientBundle B Q K, SmoothSection B Q K f)) := by
  constructor
  · intro R r
    let w := induced B Y a wY pres r
    have hn : ∀ p ∈ R, pull B Y w p = wY := induced_pull B Y a wY pres r
    have hs := smooth_of_pulls B Y a wY hwY r w hn
    have hu : UnitaryAtlas B Y wY w := by
      intro s
      obtain ⟨U, ho, hsU, σ, hσ, hσR⟩ := r.2.2 s
      refine ⟨U, ho, hsU, σ, hσ, ?_⟩
      intro t ht
      exact ⟨(hσR t ht).1, hn _ (hσR t ht).2⟩
    have hm := (smoothGUnitaryAtlas B Y a wY hwY w hs).mpr hu
    refine ⟨hn, hs, hm, ?_⟩
    intro w' hn'
    exact metrics_agree B Y r w' w (fun p hp => (hn' p hp).trans (hn p hp).symm)
  · intro w hs hm
    let H := isometries Y a wY
    let Q : Set P := {p | pull B Y w p = wY}
    have hH : (H : Set G) = {g : G | ∀ t, wY (actPair Y g⁻¹ t) = wY t} := by
      apply Set.ext
      intro g
      change g ∈ H ↔ g⁻¹ ∈ H
      constructor
      · exact fun hg => H.inv_mem hg
      · intro hg
        have hi := H.inv_mem hg
        rwa [inv_inv] at hi
    have hQ : Reduction B H Q := by
      refine ⟨isometries_closed Y a wY hwY, ?_, ?_⟩
      · intro p hp g
        change pull B Y w p = wY at hp
        change pull B Y w (B.right p g) = wY ↔ ∀ t, wY (actPair Y g t) = wY t
        rw [pull_translate B Y w p g, hp]
        exact ⟨fun h t => congrFun h t, fun h => funext h⟩
      · exact (smoothGUnitaryAtlas B Y a wY hwY w hs).mp hm
    have classify : ∀ (R : Set P) (r : Reduction B K R),
        induced B Y a wY pres r = w ↔ R ⊆ Q := by
      intro R r
      have hn := induced_pull B Y a wY pres r
      constructor
      · intro he p hp
        change pull B Y w p = wY
        rw [← he]
        exact hn p hp
      · intro hsub
        apply metrics_agree B Y r (induced B Y a wY pres r) w
        intro p hp
        have hmem : pull B Y w p = wY := hsub hp
        exact (hn p hp).trans hmem.symm
    refine ⟨hH, hQ, adapted_charts B hQ, reduction_torsor B hQ, classify, ?_⟩
    have hsat : ∀ p ∈ Q, ∀ k ∈ K, B.right p k ∈ Q :=
      fun p hp k hk => (hQ.2.1 p hp k).mpr (pres hk)
    refine Iff.trans ?_ (section_criterion B Q K hK.isClosed hsat)
    constructor
    · rintro ⟨R, r, he⟩
      exact ⟨R, r, (classify R r).mp he⟩
    · rintro ⟨R, r, hsub⟩
      exact ⟨R, r, (classify R r).mpr hsub⟩

end PrincipalBundles

end NzLean.RelativelyKahlerFibrations.KahlerReduction421

end
