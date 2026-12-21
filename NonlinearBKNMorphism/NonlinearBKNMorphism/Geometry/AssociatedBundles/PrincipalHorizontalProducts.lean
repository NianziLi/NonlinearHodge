import NonlinearBKNMorphism.Geometry.ParallelTransport.CompleteFromHorizontalProducts
import NonlinearBKNMorphism.Geometry.FlatBundles.CompletePrincipalMonodromy

/-! # Whole-fiber product charts for flat principal connections -/

noncomputable section
set_option quotPrecheck false

open Set Filter Topology CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts

universe u

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local notation "J(" M "," N ")" => (J(M).prod J(N))

/-- Holomorphic principal bundle data, given in whole-fiber trivializations
in which right translations are the ordinary right translations of the group. -/
structure PrincipalGeometry (X B G : ComplexManifold.{u}) [Group G.carrier] where
  projection : X ⟶ B
  chart : ∀ _ : B.carrier, Bundle.Trivialization G.carrier projection.toFun
  covers (b) : b ∈ (chart b).baseSet
  forward (b x) : x ∈ (chart b).source →
    MDifferentiableAt J(X) J(B,G) (chart b) x
  inverse (b q) : q ∈ (chart b).target →
    MDifferentiableAt J(B,G) J(X) (chart b).toOpenPartialHomeomorph.symm q
  right : G.carrier → (X ⟶ X)
  right_over (g x) : projection.toFun ((right g).toFun x) = projection.toFun x
  right_label (b x) : x ∈ (chart b).source → ∀ g,
    ((chart b) ((right g).toFun x)).2 = ((chart b) x).2 * g
  mul_hol : MDifferentiable J(G,G) J(G) (fun p : G.carrier × G.carrier => p.1 * p.2)
  inv_hol : MDifferentiable J(G) J(G) (fun g : G.carrier => g⁻¹)

namespace PrincipalGeometry

variable {X B G : ComplexManifold.{u}} [Group G.carrier] (P : PrincipalGeometry X B G)

local notation "f" => P.projection.toFun

/-- The horizontal splitting is equivariant for every principal right translation. -/
def Invariant (s : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x) :
    Prop :=
  ∀ g x v, mfderiv J(X) J(X) (P.right g).toFun x ((s x).val v) =
    (s ((P.right g).toFun x)).val v

section Gauge

variable (i : B.carrier) (a : B.carrier → G.carrier)

private def gaugeForward (x : X.carrier) : B.carrier × G.carrier :=
  ((P.chart i x).1, (a (P.chart i x).1)⁻¹ * (P.chart i x).2)

private def gaugeInverse (q : B.carrier × G.carrier) : X.carrier :=
  (P.chart i).toOpenPartialHomeomorph.symm (q.1, a q.1 * q.2)

private theorem gaugeForward_hol {x : X.carrier} (hx : x ∈ (P.chart i).source)
    (ha : MDifferentiableAt J(B) J(G) a (f x)) :
    MDifferentiableAt J(X) J(B,G) (P.gaugeForward i a) x := by
  let e := P.chart i
  have he := P.forward i x hx
  have hb : MDifferentiableAt J(X) J(B) (fun y => (e y).1) x :=
    mdifferentiableAt_fst.comp x he
  have h : MDifferentiableAt J(B) J(G) a (e x).1 := (e.proj_toFun x hx).symm ▸ ha
  have hi := (P.inv_hol (a (e x).1)).comp x (h.comp x hb)
  have hf : MDifferentiableAt J(X) J(G) (fun y => (e y).2) x :=
    mdifferentiableAt_snd.comp x he
  exact hb.prodMk ((P.mul_hol _).comp x (hi.prodMk hf))

private theorem gaugeInverse_hol {q : B.carrier × G.carrier} (hq : q.1 ∈ (P.chart i).baseSet)
    (ha : MDifferentiableAt J(B) J(G) a q.1) :
    MDifferentiableAt J(B,G) J(X) (P.gaugeInverse i a) q := by
  have h : MDifferentiableAt J(B,G) J(G) (fun q => a q.1) q :=
    ha.comp q mdifferentiableAt_fst
  have hm := (P.mul_hol (a q.1, q.2)).comp q (h.prodMk mdifferentiableAt_snd)
  exact (P.inverse i (q.1, a q.1 * q.2) ((P.chart i).mem_target.2 hq)).comp q
    (mdifferentiableAt_fst.prodMk hm)

private def gaugeTrivialization (U : Set B.carrier) (hU : IsOpen U)
    (sub : U ⊆ (P.chart i).baseSet) (ha : ∀ b ∈ U, MDifferentiableAt J(B) J(G) a b) :
    Bundle.Trivialization G.carrier f := by
  let e := P.chart i
  have src {x : X.carrier} (hx : f x ∈ U) : x ∈ e.source := e.mem_source.2 (sub hx)
  have tgt {q : B.carrier × G.carrier} (hq : q.1 ∈ U) : (q.1, a q.1 * q.2) ∈ e.target :=
    e.mem_target.2 (sub hq)
  refine
    { toFun := P.gaugeForward i a
      invFun := P.gaugeInverse i a
      source := f ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun x hx => ⟨(e.proj_toFun x (src hx)).symm ▸ hx, trivial⟩
      map_target' := fun q hq => show f (P.gaugeInverse i a q) ∈ U from
        (e.proj_symm_apply (tgt hq.1)).symm ▸ hq.1
      left_inv' := ?_
      right_inv' := ?_
      open_source := hU.preimage P.projection.holomorphic.continuous
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := fun x hx =>
        (P.gaugeForward_hol i a (src hx) (ha (f x) hx)).continuousAt.continuousWithinAt
      continuousOn_invFun := fun q hq =>
        (P.gaugeInverse_hol i a (sub hq.1) (ha q.1 hq.1)).continuousAt.continuousWithinAt
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x hx => e.proj_toFun x (src hx) }
  · intro x hx
    change e.toOpenPartialHomeomorph.symm ((e x).1, a (e x).1 * ((a (e x).1)⁻¹ * (e x).2)) = x
    rw [mul_inv_cancel_left]
    exact e.toOpenPartialHomeomorph.left_inv (src hx)
  · intro q hq
    have eq := e.apply_symm_apply (tgt hq.1)
    change ((e (P.gaugeInverse i a q)).1,
      (a (e (P.gaugeInverse i a q)).1)⁻¹ * (e (P.gaugeInverse i a q)).2) = q
    rw [show e (P.gaugeInverse i a q) = (q.1, a q.1 * q.2) from eq]
    simp

end Gauge

/-- A horizontal section on a neighborhood of the specified base point. -/
structure HorizontalSection (P : PrincipalGeometry X B G)
    (split : ∀ x : X.carrier, TangentSequence.HorizontalLift (E := X.model) (B := B.model)
      P.projection.toFun x) (b : B.carrier) where
  domain : Set B.carrier
  open_domain : IsOpen domain
  center : b ∈ domain
  sectionMap : B.carrier → X.carrier
  projects (t) : t ∈ domain → P.projection.toFun (sectionMap t) = t
  holomorphic (t) : t ∈ domain → MDifferentiableAt J(B) J(X) sectionMap t
  horizontal (t) : t ∈ domain → ∀ v : B.model,
    mfderiv J(B) J(X) sectionMap t v = (split (sectionMap t)).val v

variable {split : ∀ x : X.carrier,
  TangentSequence.HorizontalLift (E := X.model) (B := B.model) P.projection.toFun x}

/-- A local Frobenius chart at one point of the fiber gives a horizontal
section near the base point. -/
def horizontalSectionOfPlaques {Z : ComplexManifold.{u}}
    (R : PlaqueAtlas X B Z f) (hR : R.HorizontalFor split)
    (b : B.carrier) : HorizontalSection P split b := by
  let x := (P.chart b).toOpenPartialHomeomorph.symm (b, (1 : G.carrier))
  have hx : f x = b := (P.chart b).proj_symm_apply' (P.covers b)
  let z := (R.chart x x).2
  let U := (fun t : B.carrier => (t, z)) ⁻¹' (R.chart x).target
  refine ⟨U, (R.chart x).open_target.preimage (continuous_id.prodMk continuous_const),
    ?_, R.decode x x, ?_, ?_, ?_⟩
  · change (b, z) ∈ (R.chart x).target
    rw [← hx, ← R.projects x x (R.center x)]
    exact (R.chart x).map_source (R.center x)
  · intro t ht
    exact R.decode_proj_of_mem ht
  · intro t ht
    exact (R.inverse x (t, z) ht).comp t (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  · intro t ht v
    exact hR x t z ht v

/-- Extend one horizontal section to the entire fiber by principal right
translation. The resulting trivializations are horizontal in the sense of
the tangent splitting. -/
def horizontalProductsOfSections (sections : ∀ b, HorizontalSection P split b)
    (hInv : P.Invariant split) : HorizontalProducts X B G f split B.carrier := by
  let U (b : B.carrier) := (sections b).domain ∩ (P.chart b).baseSet
  let label (b t : B.carrier) := (P.chart b ((sections b).sectionMap t)).2
  have inChart (b t) (ht : t ∈ U b) : (sections b).sectionMap t ∈ (P.chart b).source := by
    apply (P.chart b).mem_source.2
    rw [(sections b).projects t ht.1]
    exact ht.2
  have hU (b) : IsOpen (U b) := (sections b).open_domain.inter (P.chart b).open_baseSet
  have hl (b t) (ht : t ∈ U b) : MDifferentiableAt J(B) J(G) (label b) t := by
    have h := (P.forward b _ (inChart b t ht)).comp t ((sections b).holomorphic t ht.1)
    exact mdifferentiableAt_snd.comp t h
  let charts (b : B.carrier) := P.gaugeTrivialization b (label b) (U b) (hU b) inter_subset_right (hl b)
  refine { chart := charts
           indexAt := id
           covers := fun b => ⟨(sections b).center, P.covers b⟩
           forward := ?_
           inverse := ?_
           horizontal := ?_ }
  · intro b x hx
    exact P.gaugeForward_hol b (label b) ((P.chart b).mem_source.2 hx.2) (hl b (f x) hx)
  · intro b q hq
    exact P.gaugeInverse_hol b (label b) hq.1.2 (hl b q.1 hq.1)
  · intro b t ht g v
    let L := sections b
    have value (u : B.carrier) (hu : u ∈ U b) :
        (charts b).toOpenPartialHomeomorph.symm (u, g) = (P.right g).toFun (L.sectionMap u) := by
      let x := L.sectionMap u
      let y := (P.right g).toFun x
      have hy : f y = u := (P.right_over g x).trans (L.projects u hu.1)
      have hs : y ∈ (P.chart b).source := (P.chart b).mem_source.2 (hy.symm ▸ hu.2)
      have peq := (P.chart b).symm_apply_mk_proj hs
      rw [hy, P.right_label b x (inChart b u hu) g] at peq
      exact peq
    have germ : (fun u => (charts b).toOpenPartialHomeomorph.symm (u, g)) =ᶠ[nhds t]
        (P.right g).toFun ∘ L.sectionMap :=
      (show ∀ᶠ u in 𝓝 t, u ∈ U b from (hU b).mem_nhds ht).mono fun u hu => value u hu
    rw [germ.mfderiv_eq, mfderiv_comp t ((P.right g).holomorphic _) (L.holomorphic t ht.1)]
    change mfderiv J(X) J(X) (P.right g).toFun (L.sectionMap t)
      (mfderiv J(B) J(X) L.sectionMap t v) = (split ((charts b).toOpenPartialHomeomorph.symm (t, g))).val v
    rw [L.horizontal t ht.1, hInv g (L.sectionMap t) v, value t ht]

/-- Ordinary holomorphic first integrals are enough for whole-fiber horizontal
trivializations of an invariant principal splitting. -/
def horizontalProductsOfFirstIntegrals {Z : ComplexManifold.{u}}
    (first : ∀ x, FirstIntegral split Z x) (hInv : P.Invariant split) :
    HorizontalProducts X B G f split B.carrier :=
  let R := plaques_of_firstIntegrals split P.projection.holomorphic first
  P.horizontalProductsOfSections (P.horizontalSectionOfPlaques R.val R.property) hInv

/-- The original principal splitting has horizontal lifts along all smooth
base paths. Completeness follows from local first integrals and equivariance. -/
theorem smoothCompleteOfFirstIntegrals {Z : ComplexManifold.{u}}
    (first : ∀ x, FirstIntegral split Z x) (hInv : P.Invariant split) :
    PlaqueAtlas.SmoothComplete split :=
  (P.horizontalProductsOfFirstIntegrals first hInv).smoothComplete

/-- A principal trivialization identifies its original geometric fiber with the group. -/
def fiberFrame (b : B.carrier) : G.carrier ≃ {x : X.carrier // f x = b} where
  toFun g := ⟨(P.chart b).toOpenPartialHomeomorph.symm (b, g), (P.chart b).proj_symm_apply' (P.covers b)⟩
  invFun x := (P.chart b x.val).2
  left_inv g := congrArg Prod.snd ((P.chart b).apply_symm_apply' (P.covers b))
  right_inv x := by
    apply Subtype.ext
    have hs : x.val ∈ (P.chart b).source := (P.chart b).mem_source.2 (x.property.symm ▸ P.covers b)
    change (P.chart b).toOpenPartialHomeomorph.symm (b, (P.chart b x.val).2) = x.val
    exact (congrArg (fun t => (P.chart b).toOpenPartialHomeomorph.symm (t, (P.chart b x.val).2))
      x.property.symm).trans ((P.chart b).symm_apply_mk_proj hs)

/-- The original right translations act on the complete bundle produced
by the horizontal charts. -/
def completeRightAction (hInv : P.Invariant split)
    (A : HorizontalProducts X B G f split B.carrier) :
    (A.toCompleteBundle P.projection.holomorphic).PrincipalRightAction (G := G.carrier) where
  right g := ⟨P.right g, P.right_over g, hInv g⟩
  frame := P.fiberFrame
  action b y g := by
    let x := (P.fiberFrame b y).val
    let z := (P.right g).toFun x
    have hx : f x = b := (P.fiberFrame b y).property
    have hz : f z = b := (P.right_over g x).trans hx
    have hs : x ∈ (P.chart b).source := (P.chart b).mem_source.2 (hx.symm ▸ P.covers b)
    have hzs : z ∈ (P.chart b).source := (P.chart b).mem_source.2 (hz.symm ▸ P.covers b)
    have eq := (P.chart b).symm_apply_mk_proj hzs
    rw [hz, P.right_label b x hs g,
      show (P.chart b x).2 = y from (P.fiberFrame b).left_inv y] at eq
    exact eq.symm

/-- A flat invariant principal splitting with local first integrals is complete.
This construction gives the original right action used for its monodromy. -/
def completePrincipalOfFirstIntegrals {Z : ComplexManifold.{u}}
    (first : ∀ x, FirstIntegral split Z x) (hInv : P.Invariant split) :
    Σ Y : CompleteBundle B, Y.PrincipalRightAction (G := G.carrier) :=
  let A := P.horizontalProductsOfFirstIntegrals first hInv
  ⟨A.toCompleteBundle P.projection.holomorphic, P.completeRightAction hInv A⟩

end PrincipalGeometry

end NonlinearHodge.PaperGeometry.FlatCharts
