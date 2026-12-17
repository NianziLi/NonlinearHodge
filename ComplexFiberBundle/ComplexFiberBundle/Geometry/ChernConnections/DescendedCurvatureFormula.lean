import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import ComplexFiberBundle.Geometry.Energy.TangentSymplecticConnection
import ComplexFiberBundle.Geometry.ChernConnections.BasicHamiltonianCoupling

/-!
Li–Sheng, arXiv 2602.13838v3, §4, proof of Proposition 4.24,
line 1767, equation `eq:symplectic_coupling`.

We use the real tangent models and principal atlases of Lemma426.
The principal atlas q presents the smooth associated quotient of P × Y
by the specified diagonal right action. Its frames supply smooth local
sections and group coordinates. The model L represents the Lie algebra.
We use the definition of principal curvature as the exterior derivative
of the connection form evaluated on horizontal projections.

The proof establishes the coordinate pullback rule for closed forms,
descends the basic form by differentiating the frame identity, and
computes the descended form using the inverse-action generator.
-/

namespace NzLean.RelativelyKahlerFibrations.DescendedCurvatureFormula

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.RelativeSymplectic
open NzLean.RelativelyKahlerFibrations.Lemma426

section Calculus

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private def pullB (b : Form F) (L : E →L[ℝ] F) : Form E :=
  ((b.comp L).flip.comp L).flip

private theorem skewOfDiag (b : Form E) (h : ∀ u : E, b u u = 0)
    (u v : E) : b u v = -b v u := by
  have e := h (u + v)
  rw [map_add b u v] at e
  change b u (u + v) + b v (u + v) = 0 at e
  rw [map_add, map_add, h u, h v, zero_add, add_zero] at e
  calc
    b u v = (b u v + b v u) - b v u := by abel
    _ = -b v u := by rw [e, zero_sub]

private theorem eraseOrbit (b : Form E) (h : ∀ u : E, b u u = 0)
    (u v a d : E) (ha : ∀ w : E, b a w = 0)
    (hd : ∀ w : E, b d w = 0) :
    b (u - a) (v - d) = b u v := by
  rw [map_sub b u a]
  change b u (v - d) - b a (v - d) = b u v
  rw [ha, sub_zero, map_sub, skewOfDiag b h u d, hd, neg_zero, sub_zero]

private theorem smoothFD {f : E → F} {x : E}
    (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right (by simp)

private theorem identityFD (x : E) :
    HasFDerivAt (fun t : E => t) (ContinuousLinearMap.id ℝ E) x :=
  (ContinuousLinearMap.id ℝ E).hasFDerivAt

private theorem constFD (x : E) (a : F) :
    HasFDerivAt (fun _ : E => a) (0 : E →L[ℝ] F) x := by
  apply hasFDerivAt_const

private theorem composeFD {f : E → F} {g : F → G} {x : E}
    {A : E →L[ℝ] F} {B : F →L[ℝ] G}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x)) :
    HasFDerivAt (fun t => g (f t)) (B.comp A) x := by
  have h := hg.comp x hf
  exact h

private theorem composeSmooth {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) :
    ContDiffAt ℝ ∞ (fun t => g (f t)) x := by
  have h := hg.comp x hf
  exact h

private def smoothCoeffs (C : E → Form E) (x : E) : Prop :=
  ∀ u v : E, ContDiffAt ℝ ∞
    (fun z : E × E × E => C z.1 z.2.1 z.2.2) (x,u,v)

private def closedCoeffs (C : E → Form E) (x : E) : Prop :=
  ∀ u v w : E,
    fderiv ℝ (fun t => C t v w) x u +
    fderiv ℝ (fun t => C t w u) x v +
    fderiv ℝ (fun t => C t u v) x w = 0

/-- Differentiate the joint evaluation of a pulled-back bilinear form.
The last two terms differentiate its tangent arguments. -/
private theorem evalSlope (C : F → Form F) (f : E → F) (x : E)
    (hf : ContDiffAt ℝ ∞ f x) (hC : smoothCoeffs C (f x))
    (u v w : E) :
    fderiv ℝ (fun t => C (f t) (fderiv ℝ f t v) (fderiv ℝ f t w)) x u =
      fderiv ℝ (fun t => C t (fderiv ℝ f x v) (fderiv ℝ f x w))
        (f x) (fderiv ℝ f x u) +
      C (f x) (fderiv ℝ (fderiv ℝ f) x u v) (fderiv ℝ f x w) +
      C (f x) (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w) := by
  let L := fderiv ℝ f x
  let K := fderiv ℝ (fderiv ℝ f) x
  let p : F × F × F := (f x,L v,L w)
  let b : F × F × F → ℝ := fun t => C t.1 t.2.1 t.2.2
  let J := fderiv ℝ b p
  have hb : HasFDerivAt b J p :=
    ((hC (L v) (L w)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt f L x :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hK : HasFDerivAt (fderiv ℝ f) K x :=
    ((smoothFD hf).differentiableAt (by simp)).hasFDerivAt
  have hev (a : E) : HasFDerivAt (fun t => fderiv ℝ f t a)
      (K.flip a) x := by
    simpa using hK.clm_apply (constFD x a)
  have hmain := (composeFD (hL.prodMk ((hev v).prodMk (hev w))) hb).fderiv
  have hbase : fderiv ℝ (fun t => C t (L v) (L w)) (f x) (L u) =
      J (L u,0,0) := by
    have h := composeFD
      ((identityFD (f x)).prodMk (constFD (f x) (L v,L w))) hb
    exact congrArg (fun d : F →L[ℝ] ℝ => d (L u)) h.fderiv
  have hmid (a : F) : J (0,a,0) = C (f x) a (L w) := by
    have h := composeFD ((constFD (L v) (f x)).prodMk
      ((identityFD (L v)).prodMk (constFD (L v) (L w)))) hb
    have hlin : HasFDerivAt (fun t => C (f x) t (L w))
        ((C (f x)).flip (L w)) (L v) :=
      ((C (f x)).flip (L w)).hasFDerivAt
    exact congrArg (fun d : F →L[ℝ] ℝ => d a) (h.unique hlin)
  have hlast (a : F) : J (0,0,a) = C (f x) (L v) a := by
    have h := composeFD ((constFD (L w) (f x)).prodMk
      ((constFD (L w) (L v)).prodMk (identityFD (L w)))) hb
    have hlin : HasFDerivAt (fun t => C (f x) (L v) t)
        (C (f x) (L v)) (L w) := (C (f x) (L v)).hasFDerivAt
    exact congrArg (fun d : F →L[ℝ] ℝ => d a) (h.unique hlin)
  have hparts : (L u,K u v,K u w) =
      ((L u,0,0) : F × F × F) + (0,K u v,0) + (0,0,K u w) := by
    change (L u,K u v,K u w) =
      (L u + 0 + 0,0 + K u v + 0,0 + 0 + K u w)
    simp
  calc
    _ = J (L u,K u v,K u w) :=
      congrArg (fun d : E →L[ℝ] ℝ => d u) hmain
    _ = J (L u,0,0) + J (0,K u v,0) + J (0,0,K u w) := by
      rw [hparts, map_add, map_add]
    _ = _ := by rw [← hbase, hmid, hlast]

/-- The cyclic derivative commutes with smooth pullback. Symmetry of
second derivatives and alternation cancel all second-order terms. -/
private theorem transportCoeffs {C : E → Form E} {B : F → Form F}
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hs : smoothCoeffs B (f x)) (hc : closedCoeffs B (f x))
    (ha : ∀ a : F, B (f x) a a = 0)
    (he : ∀ᶠ t in 𝓝 x, ∀ u v : E,
      C t u v = B (f t) (fderiv ℝ f t u) (fderiv ℝ f t v)) :
    smoothCoeffs C x ∧ closedCoeffs C x := by
  constructor
  · intro u v
    let p : E × E × E := (x,u,v)
    have ht : ContDiffAt ℝ ∞ (fun z : E × E × E => z.1) p :=
      contDiff_fst.contDiffAt
    have hrest : ContDiffAt ℝ ∞ (fun z : E × E × E => z.2) p :=
      contDiff_snd.contDiffAt
    have hu : ContDiffAt ℝ ∞ (fun z : E × E => z.1) (u,v) :=
      contDiff_fst.contDiffAt
    have hv : ContDiffAt ℝ ∞ (fun z : E × E => z.2) (u,v) :=
      contDiff_snd.contDiffAt
    have hd := composeSmooth ht (smoothFD hf)
    have hraw := composeSmooth
      ((composeSmooth ht hf).prodMk
        ((hd.clm_apply (composeSmooth hrest hu)).prodMk
          (hd.clm_apply (composeSmooth hrest hv))))
      (hs (fderiv ℝ f x u) (fderiv ℝ f x v))
    have h : ContDiffAt ℝ ∞ (fun z : E × E × E =>
        B (f z.1) (fderiv ℝ f z.1 z.2.1) (fderiv ℝ f z.1 z.2.2)) p := hraw
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [ht.continuousAt.eventually he] with z hz
    first
    | exact hz z.2.1 z.2.2
    | exact (hz z.2.1 z.2.2).symm
  · have df (a b : E) : fderiv ℝ (fun t => C t a b) x =
        fderiv ℝ (fun t => B (f t) (fderiv ℝ f t a) (fderiv ℝ f t b)) x := by
      have h : (fun t => C t a b) =ᶠ[𝓝 x]
          (fun t => B (f t) (fderiv ℝ f t a) (fderiv ℝ f t b)) :=
        he.mono fun t ht => ht a b
      rw [h.fderiv_eq]
    have secondSymm (a b : E) : fderiv ℝ (fderiv ℝ f) x a b =
        fderiv ℝ (fderiv ℝ f) x b a :=
      hf.isSymmSndFDerivAt (by simp) a b
    have swap (a b c : E) :
        B (f x) (fderiv ℝ f x a) (fderiv ℝ (fderiv ℝ f) x b c) =
          -B (f x) (fderiv ℝ (fderiv ℝ f) x c b) (fderiv ℝ f x a) := by
      rw [skewOfDiag (B (f x)) ha (fderiv ℝ f x a)
        (fderiv ℝ (fderiv ℝ f) x b c), secondSymm b c]
    intro u v w
    rw [df v w, df w u, df u v,
      evalSlope B f x hf hs u v w, evalSlope B f x hf hs v w u,
      evalSlope B f x hf hs w u v, swap v u w, swap w v u, swap u w v]
    refine Eq.trans ?_ (hc (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w))
    abel

end Calculus

section TangentCalculus

variable {D E F M N Z : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace D M]
  [TopologicalSpace N] [ChartedSpace E N]
  [TopologicalSpace Z] [ChartedSpace F Z]

private theorem chartD {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x) :
    HasFDerivAt (fun t : D => (chartAt E (f x)) (f ((chartAt D x).symm t)))
      (tangentD ℝ D E f x) ((chartAt D x) x) := by
  have h := hf.hasMFDerivAt.2
  have hr : Set.range (𝓘(ℝ,D)) = (Set.univ : Set D) := Set.range_id
  rw [hr, hasFDerivWithinAt_univ] at h
  exact h

private theorem chartSmooth {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f x) :
    ContDiffAt ℝ ∞
      (fun t : D => (chartAt E (f x)) (f ((chartAt D x).symm t)))
      ((chartAt D x) x) := by
  have h := (contMDiffAt_iff.mp hf).2
  have hr : Set.range (𝓘(ℝ,D)) = (Set.univ : Set D) := Set.range_id
  rw [hr, contDiffWithinAt_univ] at h
  exact h

private theorem chainD {f : M → N} {g : N → Z} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) g (f x)) (u : D) :
    tangentD ℝ D F (g ∘ f) x u =
      tangentD ℝ E F g (f x) (tangentD ℝ D E f x u) := by
  have h := (hg.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv
  exact congrArg (fun d : D →L[ℝ] F => d u) h

private theorem sameD {f g : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) g x)
    (he : f =ᶠ[𝓝 x] g) (u : D) :
    tangentD ℝ D E f x u = tangentD ℝ D E g x u := by
  let e := chartAt D x
  have hx : x ∈ e.source := mem_chart_source D x
  have h₀ : f =ᶠ[𝓝 (e.symm (e x))] g := by
    rw [e.left_inv hx]
    exact he
  have h₁ : ∀ᶠ t in 𝓝 (e x), f (e.symm t) = g (e.symm t) :=
    (e.symm.continuousAt (e.map_source hx)).eventually h₀
  have hc : (fun t : D => (chartAt E (f x)) (f ((chartAt D x).symm t)))
      =ᶠ[𝓝 ((chartAt D x) x)]
        (fun t : D => (chartAt E (g x)) (g ((chartAt D x).symm t))) := by
    filter_upwards [h₁] with t ht
    change (chartAt E (f x)) (f (e.symm t)) = (chartAt E (g x)) (g (e.symm t))
    rw [he.eq_of_nhds, ht]
  have hd := (chartD hf).fderiv
  rw [hc.fderiv_eq] at hd
  exact congrArg (fun d : D →L[ℝ] E => d u)
    (hd.symm.trans (chartD hg).fderiv)

private theorem diffId (x : M) :
    MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) (id : M → M) x := by
  apply mdifferentiableAt_id

private theorem diffConst (x : M) (y : N) :
    MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) (fun _ : M => y) x := by
  apply mdifferentiableAt_const

private theorem idD (x : M) (u : D) :
    tangentD ℝ D D (id : M → M) x u = u := by
  let e := chartAt D x
  have hx : e x ∈ e.target := e.map_source (mem_chart_source D x)
  have he : (fun t : D => e (e.symm t)) =ᶠ[𝓝 (e x)] (fun t => t) := by
    filter_upwards [e.open_target.mem_nhds hx] with t ht
    exact e.right_inv ht
  have hd : fderiv ℝ (fun t : D => e (e.symm t)) (e x) =
      tangentD ℝ D D (id : M → M) x :=
    (chartD (diffId (D := D) x)).fderiv
  rw [he.fderiv_eq] at hd
  exact congrArg (fun d : D →L[ℝ] D => d u)
    (hd.symm.trans (identityFD (e x)).fderiv)

private theorem constD (x : M) (y : N) (u : D) :
    tangentD ℝ D E (fun _ : M => y) x u = 0 := by
  have h := chartD (diffConst (D := D) (E := E) x y)
  exact congrArg (fun d : D →L[ℝ] E => d u) (h.fderiv.symm.trans
    (constFD ((chartAt D x) x) ((chartAt E y) y)).fderiv)

private theorem vectorD {f : D → E} {x : D}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x) :
    tangentD ℝ D E f x = fderiv ℝ f x :=
  (chartD hf).fderiv.symm

/-- Use the product atlas on the ordinary normed product model. -/
private theorem mdPair {f : M → N} {g : M → Z} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,F) g x) :
    letI : ChartedSpace (E × F) (N × Z) := prodChartedSpace E N F Z
    MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E × F) (fun t => (f t,g t)) x := by
  letI : ChartedSpace (E × F) (N × Z) := prodChartedSpace E N F Z
  change MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E × F) (fun t => (f t,g t)) x
  have h := hf.prodMk hg
  rw [modelWithCornersSelf_prod]
  exact h

private theorem pairD {f : M → N} {g : M → Z} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,F) g x) (u : D) :
    letI : ChartedSpace (E × F) (N × Z) := prodChartedSpace E N F Z
    tangentD ℝ D (E × F) (fun t => (f t,g t)) x u =
      (tangentD ℝ D E f x u,tangentD ℝ D F g x u) := by
  letI : ChartedSpace (E × F) (N × Z) := prodChartedSpace E N F Z
  change tangentD ℝ D (E × F) (fun t => (f t,g t)) x u =
    (tangentD ℝ D E f x u,tangentD ℝ D F g x u)
  have hp : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E × F)
      (fun t => (f t,g t)) x := mdPair hf hg
  have h := chartD hp
  have h' := (chartD hf).prodMk (chartD hg)
  exact congrArg (fun d : D →L[ℝ] (E × F) => d u) (h.unique h')

private theorem leftMD (a : M × N → Z)
    (ha : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,E))) 𝓘(ℝ,F) ∞ a)
    (x : M) (y : N) :
    MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,F) (fun z => a (z,y)) x := by
  have h := (ha (x,y)).mdifferentiableAt (by simp)
  have hp := (diffId (D := D) x).prodMk (diffConst (D := D) (E := E) x y)
  have hc := h.comp x hp
  exact hc

private theorem rightMD (a : M × N → Z)
    (ha : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,E))) 𝓘(ℝ,F) ∞ a)
    (x : M) (y : N) :
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) (fun z => a (x,z)) y := by
  have h := (ha (x,y)).mdifferentiableAt (by simp)
  have hp := (diffConst (D := E) (E := D) y x).prodMk (diffId (D := E) y)
  have hc := h.comp y hp
  exact hc

/-- Split the differential of the principal action into the contribution
of the point and the contribution of the moving group coordinate. -/
private theorem splitD {a : M × N → M} {f : M → M} {g : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) g x)
    (ha : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,E))) 𝓘(ℝ,D) ∞ a) (u : D) :
    tangentD ℝ D D (fun z => a (f z,g z)) x u =
      tangentD ℝ D D (fun z => a (z,g x)) (f x) (tangentD ℝ D D f x u) +
      tangentD ℝ E D (fun z => a (f x,z)) (g x) (tangentD ℝ D E g x u) := by
  letI : ChartedSpace (D × E) (M × N) := prodChartedSpace D M E N
  have hA : MDifferentiableAt 𝓘(ℝ,D × E) 𝓘(ℝ,D) a (f x,g x) := by
    have h := (ha (f x,g x)).mdifferentiableAt (by simp)
    rw [modelWithCornersSelf_prod]
    exact h
  have hi := diffId (D := D) (f x)
  have hj := diffId (D := E) (g x)
  have hc := diffConst (D := D) (E := E) (f x) (g x)
  have hd := diffConst (D := E) (E := D) (g x) (f x)
  have hp : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D × E)
      (fun z => (f z,g z)) x := mdPair hf hg
  have hl : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D × E)
      (fun z : M => (id z,g x)) (f x) := mdPair hi hc
  have hr : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,D × E)
      (fun z : N => (f x,id z)) (g x) := mdPair hd hj
  let v := tangentD ℝ D D f x u
  let w := tangentD ℝ D E g x u
  let A := tangentD ℝ (D × E) D a (f x,g x)
  have h := chainD hp hA u
  have h₁ := chainD hl hA v
  have h₂ := chainD hr hA w
  have ep : tangentD ℝ D (D × E) (fun z => (f z,g z)) x u = (v,w) :=
    pairD hf hg u
  have el : tangentD ℝ D (D × E) (fun z : M => (id z,g x)) (f x) v =
      (v,0) := by
    have e := pairD hi hc v
    exact e.trans (congrArg₂ (fun b : D => fun c : E => (b,c))
      (idD (f x) v) (constD (E := E) (f x) (g x) v))
  have er : tangentD ℝ E (D × E) (fun z : N => (f x,id z)) (g x) w =
      (0,w) := by
    have e := pairD hd hj w
    exact e.trans (congrArg₂ (fun b : D => fun c : E => (b,c))
      (constD (E := D) (g x) (f x) w) (idD (g x) w))
  rw [ep] at h
  rw [el] at h₁
  rw [er] at h₂
  have hadd : ((v,0) : D × E) + (0,w) = (v,w) :=
    Prod.ext (add_zero v) (zero_add w)
  calc
    _ = A (v,w) := h
    _ = A (v,0) + A (0,w) := by rw [← map_add, hadd]
    _ = _ := congrArg₂ (fun b c : D => b + c) h₁.symm h₂.symm

private theorem separateD {f : M → M} {g : N → N} {x : M} {y : N}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) g y)
    (hfg :
      letI : ChartedSpace (D × E) (M × N) := prodChartedSpace D M E N
      MDifferentiableAt 𝓘(ℝ,D × E) 𝓘(ℝ,D × E)
        (fun z : M × N => (f z.1,g z.2)) (x,y)) (u : D × E) :
    letI : ChartedSpace (D × E) (M × N) := prodChartedSpace D M E N
    tangentD ℝ (D × E) (D × E) (fun z : M × N => (f z.1,g z.2)) (x,y) u =
      (tangentD ℝ D D f x u.1,tangentD ℝ E E g y u.2) := by
  letI : ChartedSpace (D × E) (M × N) := prodChartedSpace D M E N
  have hh : MDifferentiableAt 𝓘(ℝ,D × E) 𝓘(ℝ,D × E)
      (fun z : M × N => (f z.1,g z.2)) (x,y) := hfg
  let p := ((chartAt D x) x,(chartAt E y) y)
  have h₁ : HasFDerivAt (fun z : D × E => z.1)
      (ContinuousLinearMap.fst ℝ D E) p :=
    (ContinuousLinearMap.fst ℝ D E).hasFDerivAt
  have h₂ : HasFDerivAt (fun z : D × E => z.2)
      (ContinuousLinearMap.snd ℝ D E) p :=
    (ContinuousLinearMap.snd ℝ D E).hasFDerivAt
  have h := (composeFD h₁ (chartD hf)).prodMk (composeFD h₂ (chartD hg))
  exact congrArg (fun d : (D × E) →L[ℝ] (D × E) => d u)
    ((chartD hh).unique h)

private theorem forwardChart [IsManifold 𝓘(ℝ,D) ∞ M]
    (a b : M) (hb : b ∈ (chartAt D a).source) :
    MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) (chartAt D a) b := by
  have h : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (chartAt D a) (chartAt D a).source := by
    apply contMDiffOn_chart
  exact (h.contMDiffAt ((chartAt D a).open_source.mem_nhds hb)).mdifferentiableAt
    (by simp)

private theorem inverseChart [IsManifold 𝓘(ℝ,D) ∞ M]
    (a : M) (t : D) (ht : t ∈ (chartAt D a).target) :
    MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) (chartAt D a).symm t := by
  have h : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞
      (chartAt D a).symm (chartAt D a).target := by
    apply contMDiffOn_chart_symm
  exact (h.contMDiffAt ((chartAt D a).open_target.mem_nhds ht)).mdifferentiableAt
    (by simp)

private def chartForm (β : M → Form D) (a : M) (t : D) : Form D :=
  pullB (β ((chartAt D a).symm t)) (tangentD ℝ D D (chartAt D a).symm t)

/-- Pullback by a smooth local section preserves smoothness and
closedness. The equality of forms is needed only on its open domain. -/
private theorem localTransfer [IsManifold 𝓘(ℝ,D) ∞ M]
    [IsManifold 𝓘(ℝ,E) ∞ N]
    {Ω : M → Form D} (hΩ : SmoothClosed Ω)
    {θ : N → Form E} (x : N) {U : Set N} (hU : IsOpen U) (hx : x ∈ U)
    (s : N → M) (hs : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ s z)
    (heval : ∀ z ∈ U, ∀ u v : E,
      θ z u v = Ω (s z) (tangentD ℝ E D s z u) (tangentD ℝ E D s z v)) :
    smoothCoeffs (chartForm θ x) ((chartAt E x) x) ∧
      closedCoeffs (chartForm θ x) ((chartAt E x) x) := by
  let e := chartAt E x
  let d := chartAt D (s x)
  let c : E → D := fun t => d (s (e.symm t))
  have hx₀ : x ∈ e.source := mem_chart_source E x
  have hx₁ : e x ∈ e.target := e.map_source hx₀
  have he : e.symm (e x) = x := e.left_inv hx₀
  have hcs : ContDiffAt ℝ ∞ c (e x) := chartSmooth (hs x hx)
  have hc₀ : c (e x) = d (s x) := by
    change d (s (e.symm (e x))) = d (s x)
    rw [he]
  refine transportCoeffs (C := chartForm θ x) (B := chartForm Ω (s x))
    hcs ?_ ?_ ?_ ?_
  · rw [hc₀]
    exact hΩ.2.1 (s x)
  · rw [hc₀]
    exact hΩ.2.2 (s x)
  · intro a
    exact hΩ.1 _ _
  · have hsrc : ∀ᶠ a in 𝓝 (s x), a ∈ d.source :=
      d.open_source.mem_nhds (mem_chart_source D (s x))
    have hu : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
    have hnear : ∀ᶠ z in 𝓝 (e.symm (e x)), z ∈ U ∧ s z ∈ d.source := by
      rw [he]
      exact hu.and ((hs x hx).continuousAt.eventually hsrc)
    have hnear' : ∀ᶠ t in 𝓝 (e x), e.symm t ∈ U ∧ s (e.symm t) ∈ d.source :=
      (e.symm.continuousAt hx₁).eventually hnear
    filter_upwards [hnear', e.open_target.mem_nhds hx₁] with t ht ht'
    have hψ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm t :=
      inverseChart (D := E) x t ht'
    have hσ := (hs (e.symm t) ht.1).mdifferentiableAt (by simp)
    have hg := hσ.comp t hψ
    have hforward := forwardChart (D := D) (s x) (s (e.symm t)) ht.2
    have hc' := hforward.comp t hg
    have hc : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,D) c t := hc'
    have hd : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) d.symm (c t) :=
      inverseChart (D := D) (s x) (c t) (d.map_source ht.2)
    have hm : ∀ᶠ a in 𝓝 (s (e.symm t)), a ∈ d.source :=
      d.open_source.mem_nhds ht.2
    have heq : (d.symm ∘ c) =ᶠ[𝓝 t] (s ∘ e.symm) :=
      (hg.continuousAt.eventually hm).mono fun z hz => d.left_inv hz
    have chain (b : E) :
        tangentD ℝ D D d.symm (c t) (fderiv ℝ c t b) =
          tangentD ℝ E D s (e.symm t) (tangentD ℝ E E e.symm t b) := by
      calc
        _ = tangentD ℝ E D (d.symm ∘ c) t b := by
          rw [chainD hc hd b, vectorD hc]
        _ = tangentD ℝ E D (s ∘ e.symm) t b :=
          sameD (hd.comp t hc) hg heq b
        _ = _ := chainD hψ hσ b
    have hpt : d.symm (c t) = s (e.symm t) := d.left_inv ht.2
    intro u v
    change θ (e.symm t) (tangentD ℝ E E e.symm t u)
        (tangentD ℝ E E e.symm t v) =
      Ω (d.symm (c t)) (tangentD ℝ D D d.symm (c t) (fderiv ℝ c t u))
        (tangentD ℝ D D d.symm (c t) (fderiv ℝ c t v))
    rw [heval (e.symm t) ht.1, chain u, chain v, hpt]

end TangentCalculus

section Descent

variable {D L W M H X : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace M] [ChartedSpace D M]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace X] [ChartedSpace W X]

private def pulls (q : PrincipalAtlas ℝ W L D X H M)
    (θ : X → Form W) (Ω : M → Form D) : Prop :=
  ∀ (a : M) (u v : D),
    θ (q.proj a) (tangentD ℝ D W q.proj a u)
      (tangentD ℝ D W q.proj a v) = Ω a u v

/-- The differential of a section is a right inverse to the differential
of the projection. This also establishes injectivity of pullback. -/
private theorem fromSection (q : PrincipalAtlas ℝ W L D X H M)
    (θ : X → Form W) (Ω : M → Form D) (hp : pulls q θ Ω)
    {U : Set X} (ho : IsOpen U) (s : X → M)
    (hs : ∀ x ∈ U, q.proj (s x) = x ∧ ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,D) ∞ s x) :
    ∀ x ∈ U, ∀ u v : W,
      θ x u v = Ω (s x) (tangentD ℝ W D s x u) (tangentD ℝ W D s x v) := by
  intro x hx u v
  have hd := (hs x hx).2.mdifferentiableAt (by simp)
  have hq := (q.regularProj (s x)).mdifferentiableAt (by simp)
  have he : (q.proj ∘ s) =ᶠ[𝓝 x] (id : X → X) := by
    filter_upwards [ho.mem_nhds hx] with t ht
    exact (hs t ht).1
  have dr (b : W) :
      tangentD ℝ D W q.proj (s x) (tangentD ℝ W D s x b) = b :=
    (chainD hd hq b).symm.trans
      ((sameD (hq.comp x hd) (diffId (D := W) x) he b).trans (idD x b))
  have h := hp (s x) (tangentD ℝ W D s x u) (tangentD ℝ W D s x v)
  rw [(hs x hx).1, dr u, dr v] at h
  exact h

/-- Differentiate the principal frame identity a = s(q(a)) · r(a).
The moving group coordinate contributes the fundamental vector obtained
by differentiating r(a)⁻¹ r at a. -/
private theorem frameDifferential [LieGroup 𝓘(ℝ,L) ∞ H]
    (q : PrincipalAtlas ℝ W L D X H M) (a : M)
    (U : Set X) (s : X → M) (r : M → H)
    (ho : IsOpen U) (ha : q.proj a ∈ U)
    (hs : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,D) ∞ s (q.proj a))
    (hr : ∀ b : M, q.proj b ∈ U → q.act (s (q.proj b),r b) = b ∧
      ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,L) ∞ r b) :
    ∃ ξ : D → L, ∀ u : D,
      tangentD ℝ D D (fun z => q.act (z,r a)) (s (q.proj a))
        (tangentD ℝ W D s (q.proj a) (tangentD ℝ D W q.proj a u)) =
      u - tangentD ℝ L D (fun k : H => q.act (a,k)) 1 (ξ u) := by
  let k : M → H := fun b => (r a)⁻¹ * r b
  have hk₀ : k a = 1 := by simp [k]
  have hq := (q.regularProj a).mdifferentiableAt (by simp)
  have hσ := hs.mdifferentiableAt (by simp)
  have hτ := (hr a ha).2.mdifferentiableAt (by simp)
  have hc : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,L) ∞ (fun _ : M => (r a)⁻¹) a :=
    contMDiffAt_const
  have hk : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,L) k a :=
    (hc.mul (hr a ha).2).mdifferentiableAt (by simp)
  have ev : ∀ᶠ x in 𝓝 (q.proj a), x ∈ U := ho.mem_nhds ha
  have hre : (fun b => q.act (s (q.proj b),r b)) =ᶠ[𝓝 a] (id : M → M) :=
    (hq.continuousAt.eventually ev).mono fun b hb => (hr b hb).1
  have vert (u : D) :
      tangentD ℝ L D (fun h : H => q.act (s (q.proj a),h)) (r a)
          (tangentD ℝ D L r a u) =
        tangentD ℝ L D (fun h : H => q.act (a,h)) 1 (tangentD ℝ D L k a u) := by
    have e : ((fun h : H => q.act (s (q.proj a),h)) ∘ r) =
        ((fun h : H => q.act (a,h)) ∘ k) := by
      funext b
      have h := q.rightMul (s (q.proj a)) (r a) ((r a)⁻¹ * r b)
      rw [(hr a ha).1, ← mul_assoc, mul_inv_cancel, one_mul] at h
      exact h.symm
    have h₁ := chainD hτ
      (rightMD (D := D) (E := L) (F := D) q.act q.regularAct
        (s (q.proj a)) (r a)) u
    have h₂ := chainD hk
      (rightMD (D := D) (E := L) (F := D) q.act q.regularAct a (k a)) u
    rw [e] at h₁
    rw [hk₀] at h₂
    exact h₁.symm.trans h₂
  refine ⟨fun u => tangentD ℝ D L k a u, ?_⟩
  intro u
  have hf := hσ.comp a hq
  have hact := (q.regularAct (s (q.proj a),r a)).mdifferentiableAt (by simp)
  have hcomp := hact.comp a (hf.prodMk hτ)
  have hsplit := splitD (a := q.act) hf hτ q.regularAct u
  apply eq_sub_iff_add_eq.mpr
  rw [← chainD hq hσ u, ← vert u]
  exact hsplit.symm.trans
    ((sameD hcomp (diffId (D := D) a) hre u).trans (idD a u))

/-- Descend an invariant horizontal closed two-form. Local sections choose
representatives and lifts, and the frame calculation proves the pullback
identity for every representative and every pair of lifts. -/
private theorem descend [LieGroup 𝓘(ℝ,L) ∞ H]
    [IsManifold 𝓘(ℝ,D) ∞ M] [IsManifold 𝓘(ℝ,W) ∞ X]
    (q : PrincipalAtlas ℝ W L D X H M) (Ω : M → Form D)
    (hΩ : SmoothClosed Ω)
    (hi : ∀ (k : H) (a : M) (u v : D),
      Ω (q.act (a,k)) (tangentD ℝ D D (fun z => q.act (z,k)) a u)
        (tangentD ℝ D D (fun z => q.act (z,k)) a v) = Ω a u v)
    (hv : ∀ (a : M) (ξ : L) (v : D),
      Ω a (tangentD ℝ L D (fun k : H => q.act (a,k)) 1 ξ) v = 0) :
    ∃ θ : X → Form W, SmoothClosed θ ∧ pulls q θ Ω ∧
      ∀ β : X → Form W, pulls q β Ω → β = θ := by
  have atPoint (x : X) : ∃ b : Form W, (∀ u : W, b u u = 0) ∧
      ∀ a : M, q.proj a = x → ∀ u v : D,
        b (tangentD ℝ D W q.proj a u) (tangentD ℝ D W q.proj a v) = Ω a u v := by
    obtain ⟨U,s,r,ho,hx,hs,hr⟩ := q.frames x
    refine ⟨pullB (Ω (s x)) (tangentD ℝ W D s x), fun u => hΩ.1 _ _, ?_⟩
    intro a ha u v
    subst x
    obtain ⟨ξ,hξ⟩ := frameDifferential q a U s r ho hx (hs _ hx).2.1 hr
    change Ω (s (q.proj a))
        (tangentD ℝ W D s (q.proj a) (tangentD ℝ D W q.proj a u))
        (tangentD ℝ W D s (q.proj a) (tangentD ℝ D W q.proj a v)) = Ω a u v
    rw [← hi (r a) (s (q.proj a)), (hr a hx).1, hξ u, hξ v]
    exact eraseOrbit (Ω a) (hΩ.1 a) u v _ _ (hv a (ξ u)) (hv a (ξ v))
  let θ : X → Form W := fun x => Classical.choose (atPoint x)
  have hp : pulls q θ Ω := by
    intro a u v
    exact (Classical.choose_spec (atPoint (q.proj a))).2 a rfl u v
  refine ⟨θ, ?_, hp, ?_⟩
  · have loc (x : X) : smoothCoeffs (chartForm θ x) ((chartAt W x) x) ∧
        closedCoeffs (chartForm θ x) ((chartAt W x) x) := by
      obtain ⟨U,s,r,ho,hx,hs,hr⟩ := q.frames x
      have hsection : ∀ z ∈ U, q.proj (s z) = z ∧
          ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,D) ∞ s z :=
        fun z hz => ⟨(hs z hz).1,(hs z hz).2.1⟩
      exact localTransfer hΩ (θ := θ) x ho hx s
        (fun z hz => (hsection z hz).2) (fromSection q θ Ω hp ho s hsection)
    exact ⟨fun x => (Classical.choose_spec (atPoint x)).1,
      fun x => (loc x).1, fun x => (loc x).2⟩
  · intro β hβ
    funext x
    obtain ⟨U,s,r,ho,hx,hs,hr⟩ := q.frames x
    have hsection : ∀ z ∈ U, q.proj (s z) = z ∧
        ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,D) ∞ s z :=
      fun z hz => ⟨(hs z hz).1,(hs z hz).2.1⟩
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (fromSection q β Ω hβ ho s hsection x hx u v).trans
      (fromSection q θ Ω hp ho s hsection x hx u v).symm

end Descent

section Curvature

variable {B L T V S H P Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]
  [TopologicalSpace Y] [ChartedSpace V Y]
  {π : PrincipalAtlas ℝ B L T S H P}

/-- The Lie-algebra-valued connection coefficient in the chart at p. -/
def connectionInChart (A : PrincipalConnection π) (p : P) (w t : T) : L :=
  let ψ : T → P := (chartAt T p).symm
  A.form (ψ t) (tangentD ℝ T T ψ t w)

/-- Principal curvature F_A = (dA)^{hor}. The horizontal projections are
obtained by lifting the projected tangent vectors. The two derivatives
compute dA in a commuting coordinate frame. -/
def horizontalCurvature (A : PrincipalConnection π) (p : P) (v w : T) : L :=
  let v₀ := A.horizontal p (tangentD ℝ T B π.proj p v)
  let w₀ := A.horizontal p (tangentD ℝ T B π.proj p w)
  fderiv ℝ (connectionInChart A p w₀) ((chartAt T p) p) v₀ -
    fderiv ℝ (connectionInChart A p v₀) ((chartAt T p) p) w₀

/-- On a horizontal second argument the derivative in Y of the moment
pairing vanishes. Its derivative in P is the moment covector applied to
the derivative of the connection coefficient. -/
private theorem horizontalVariation (A : PrincipalConnection π)
    (μ : Y → L →L[ℝ] ℝ) (p : P) (y : Y) (v w : T) (u z : V)
    (hw : A.form p w = 0) :
    productVariation
      (fun (a : P × Y) (b : T × V) => μ a.2 (A.form a.1 b.1))
      p y (v,u) (w,z) =
      μ y (fderiv ℝ (connectionInChart A p w) ((chartAt T p) p) v) := by
  let e := chartAt T p
  have hs : ContDiffAt ℝ ∞ (fun a : T × T =>
      A.form (e.symm a.1) (tangentD ℝ T T e.symm a.1 a.2)) (e p,w) :=
    A.smoothForm p w
  have ht : ContDiffAt ℝ ∞ (fun t : T => (t,w)) (e p) :=
    contDiffAt_id.prodMk contDiffAt_const
  have hd₀ := (composeSmooth ht hs).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (connectionInChart A p w) (e p) := hd₀
  have he : coefficientDerivative (fun a b => μ y (A.form a b)) p v w =
      μ y (fderiv ℝ (connectionInChart A p w) ((chartAt T p) p) v) := by
    have h := (composeFD hd.hasFDerivAt (μ y).hasFDerivAt).fderiv
    exact congrArg (fun d : T →L[ℝ] ℝ => d v) h
  change coefficientDerivative (fun a b => μ y (A.form a b)) p v w +
    coefficientDerivative (fun a _ => μ a (A.form p w)) y u z = _
  rw [he]
  simp [coefficientDerivative, hw]

/-- Subtract the two diagonal fundamental vectors. The connection's
splitting law identifies the corrected principal arguments with their
horizontal projections. -/
private theorem upstairsFormula (A : PrincipalConnection π) (ρ : H → Y → Y)
    (η : Y → Form V) (μ : Y → L →L[ℝ] ℝ) (Ω : P × Y → Form (T × V))
    (hform : ∀ (p : P) (y : Y) (a b : T × V),
      Ω (p,y) a b = symplecticCoupling A.form μ η p y a b)
    (halt : ∀ (a : P × Y) (b : T × V), Ω a b b = 0)
    (hzero : ∀ (p : P) (y : Y) (ξ : L) (b : T × V),
      Ω (p,y) (tangentD ℝ L T (fun k : H => π.act (p,k)) 1 ξ,
        tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1 ξ) b = 0)
    (p : P) (y : Y) (v w : T) (u z : V) :
    Ω (p,y) (v,u) (w,z) =
      η y (u - tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1 (A.form p v))
        (z - tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1 (A.form p w)) -
      μ y (horizontalCurvature A p v w) := by
  let τ := tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1
  let δ : L → T × V := fun ξ =>
    (tangentD ℝ L T (fun k : H => π.act (p,k)) 1 ξ,τ ξ)
  let v₀ := A.horizontal p (tangentD ℝ T B π.proj p v)
  let w₀ := A.horizontal p (tangentD ℝ T B π.proj p w)
  let u₀ := u - τ (A.form p v)
  let z₀ := z - τ (A.form p w)
  have correct (t : T) (b : V) : (t,b) - δ (A.form p t) =
      (A.horizontal p (tangentD ℝ T B π.proj p t),b - τ (A.form p t)) := by
    apply Prod.ext
    · exact sub_eq_iff_eq_add.mpr (A.decompose p t).symm
    · rfl
  have he := eraseOrbit (Ω (p,y)) (halt (p,y)) (v,u) (w,z)
    (δ (A.form p v)) (δ (A.form p w))
    (hzero p y (A.form p v)) (hzero p y (A.form p w))
  rw [correct v u, correct w z] at he
  rw [← he, hform]
  change symplecticCoupling A.form μ η p y (v₀,u₀) (w₀,z₀) =
    η y u₀ z₀ - μ y (horizontalCurvature A p v w)
  have hv : A.form p v₀ = 0 := A.kills p _
  have hw : A.form p w₀ = 0 := A.kills p _
  unfold symplecticCoupling productExterior
  rw [horizontalVariation A μ p y v₀ w₀ u₀ z₀ hw,
    horizontalVariation A μ p y w₀ v₀ z₀ u₀ hv]
  let d₁ := fderiv ℝ (connectionInChart A p w₀) ((chartAt T p) p) v₀
  let d₂ := fderiv ℝ (connectionInChart A p v₀) ((chartAt T p) p) w₀
  change η y u₀ z₀ - (μ y d₁ - μ y d₂) = η y u₀ z₀ - μ y (d₁ - d₂)
  rw [map_sub (μ y)]

/-- Descent and the horizontal curvature identity in Proposition 4.24.
The map q.proj is the associated quotient projection. The pullback
identity characterizes θ even among all bilinear form fields. The last
conclusion evaluates it on arbitrary projected tangent vectors. -/
theorem descended_curvature_formula
    {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace X] [ChartedSpace W X]
    [IsManifold 𝓘(ℝ,W) ∞ X]
    [IsManifold 𝓘(ℝ,T) ∞ P] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [LieGroup 𝓘(ℝ,L) ∞ H] [IsManifold 𝓘(ℝ,B) ∞ S]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [IsManifold 𝓘(ℂ,V) ∞ Y]
    (A : PrincipalConnection π) (ρ : H → Y → Y)
    (actOne : ∀ y : Y, ρ 1 y = y)
    (actMul : ∀ (k l : H) (y : Y), ρ (k * l) y = ρ k (ρ l y))
    (actSmooth : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,L))) 𝓘(ℝ,V) ∞
      (fun z : Y × H => ρ (z.2⁻¹) z.1))
    (actHol : ∀ k : H, MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (ρ k))
    (η : Y → Form V) (hη : SmoothClosed η)
    (type11 : ∀ (y : Y) (u v : V),
      η y (Complex.I • u) (Complex.I • v) = η y u v)
    (positive : ∀ (y : Y) (u : V), u ≠ 0 → 0 < η y u (Complex.I • u))
    (preserves : ∀ (k : H) (y : Y) (u v : V),
      η (ρ k y) (tangentD ℝ V V (ρ k) y u)
        (tangentD ℝ V V (ρ k) y v) = η y u v)
    (μ : Y → L →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ)
    (equivariant : ∀ (k : H) (y : Y) (ξ : L),
      μ (ρ (k⁻¹) y) (tangentD ℝ L L (fun h : H => k⁻¹ * h * k) 1 ξ) = μ y ξ)
    (moment : ∀ (y : Y) (ξ : L) (v : V),
      tangentD ℝ V ℝ (fun z => μ z ξ) y v =
        -(η y (tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1 ξ) v)) :
    letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
    ∀ (q : PrincipalAtlas ℝ W L (T × V) X H (P × Y)),
      (∀ (a : P × Y) (k : H),
        q.act (a,k) = (π.act (a.1,k),ρ (k⁻¹) a.2)) →
      ∃ θ : X → Form W, SmoothClosed θ ∧
        (∀ (p : P) (y : Y) (a b : T × V),
          θ (q.proj (p,y)) (tangentD ℝ (T × V) W q.proj (p,y) a)
            (tangentD ℝ (T × V) W q.proj (p,y) b) =
              symplecticCoupling A.form μ η p y a b) ∧
        (∀ β : X → Form W,
          (∀ (p : P) (y : Y) (a b : T × V),
            β (q.proj (p,y)) (tangentD ℝ (T × V) W q.proj (p,y) a)
              (tangentD ℝ (T × V) W q.proj (p,y) b) =
                symplecticCoupling A.form μ η p y a b) → β = θ) ∧
        ∀ (p : P) (y : Y) (v w : T) (u z : V),
          θ (q.proj (p,y)) (tangentD ℝ (T × V) W q.proj (p,y) (v,u))
            (tangentD ℝ (T × V) W q.proj (p,y) (w,z)) =
            η y (u - tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1 (A.form p v))
              (z - tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1 (A.form p w)) -
            μ y (horizontalCurvature A p v w) := by
  letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
  refine fun q diagonal => ?_
  obtain ⟨Ω,hform,hclosed,hinv,hzero⟩ :=
    NzLean.RelativelyKahlerFibrations.BasicHamiltonianCoupling.closed_and_basic
      A ρ actOne actMul actSmooth actHol η hη type11 positive preserves
      μ hμ equivariant moment
  have hi : ∀ (k : H) (a : P × Y) (b c : T × V),
      Ω (q.act (a,k))
        (tangentD ℝ (T × V) (T × V) (fun t => q.act (t,k)) a b)
        (tangentD ℝ (T × V) (T × V) (fun t => q.act (t,k)) a c) =
          Ω a b c := by
    rintro k ⟨p,y⟩ b c
    let f : P → P := fun t => π.act (t,k)
    let g : Y → Y := ρ (k⁻¹)
    have hf₀ := leftMD (D := T) (E := L) (F := T) π.act π.regularAct p k
    have hg₀ := leftMD (D := V) (E := L) (F := V)
      (fun z : Y × H => ρ (z.2⁻¹) z.1) actSmooth y k
    have hf : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,T) f p := hf₀
    have hg : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) g y := hg₀
    have e : (fun a : P × Y => q.act (a,k)) =
        (fun a : P × Y => (f a.1,g a.2)) := funext fun a => diagonal a k
    have hm := leftMD (D := T × V) (E := L) (F := T × V)
      q.act q.regularAct (p,y) k
    rw [e] at hm
    have eb : tangentD ℝ (T × V) (T × V)
        (fun a : P × Y => (f a.1,g a.2)) (p,y) b =
        (tangentD ℝ T T f p b.1,tangentD ℝ V V g y b.2) :=
      separateD hf hg hm b
    have ec : tangentD ℝ (T × V) (T × V)
        (fun a : P × Y => (f a.1,g a.2)) (p,y) c =
        (tangentD ℝ T T f p c.1,tangentD ℝ V V g y c.2) :=
      separateD hf hg hm c
    rw [diagonal (p,y) k, e, eb, ec]
    exact hinv k p y b c
  have hv : ∀ (a : P × Y) (ξ : L) (b : T × V),
      Ω a (tangentD ℝ L (T × V) (fun k : H => q.act (a,k)) 1 ξ) b = 0 := by
    rintro ⟨p,y⟩ ξ b
    have e : (fun k : H => q.act ((p,y),k)) =
        (fun k : H => (π.act (p,k),ρ (k⁻¹) y)) := funext (diagonal (p,y))
    rw [e]
    exact hzero p y ξ b
  have hcomponents : ∀ (p : P) (y : Y) (ξ : L) (b : T × V),
      Ω (p,y) (tangentD ℝ L T (fun k : H => π.act (p,k)) 1 ξ,
        tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1 ξ) b = 0 := by
    intro p y ξ b
    have hf := rightMD (D := T) (E := L) (F := T)
      π.act π.regularAct p (1 : H)
    have hg₀ := rightMD (D := V) (E := L) (F := V)
      (fun z : Y × H => ρ (z.2⁻¹) z.1) actSmooth y (1 : H)
    have hg : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,V)
        (fun k : H => ρ (k⁻¹) y) 1 := hg₀
    have e : tangentD ℝ L (T × V)
        (fun k : H => (π.act (p,k),ρ (k⁻¹) y)) 1 ξ =
        (tangentD ℝ L T (fun k : H => π.act (p,k)) 1 ξ,
          tangentD ℝ L V (fun k : H => ρ (k⁻¹) y) 1 ξ) :=
      pairD hf hg ξ
    exact (congrArg (fun t : T × V => Ω (p,y) t b) e.symm).trans
      (hzero p y ξ b)
  have hprod : IsManifold ((𝓘(ℝ,T)).prod (𝓘(ℝ,V))) ∞ (P × Y) :=
    inferInstance
  haveI : IsManifold 𝓘(ℝ,T × V) ∞ (P × Y) := by
    rw [modelWithCornersSelf_prod]
    exact hprod
  obtain ⟨θ,hθ,hpull,hunique⟩ := descend q Ω hclosed hi hv
  refine ⟨θ,hθ,?_,?_,?_⟩
  · intro p y a b
    exact (hpull (p,y) a b).trans (hform p y a b)
  · intro β hβ
    apply hunique β
    rintro ⟨p,y⟩ a b
    exact (hβ p y a b).trans (hform p y a b).symm
  · intro p y v w u z
    exact (hpull (p,y) (v,u) (w,z)).trans
      (upstairsFormula A ρ η μ Ω hform hclosed.1 hcomponents p y v w u z)

end Curvature

end

end NzLean.RelativelyKahlerFibrations.DescendedCurvatureFormula
