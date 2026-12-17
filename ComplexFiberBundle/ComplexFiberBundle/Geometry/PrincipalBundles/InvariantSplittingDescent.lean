import Mathlib.Geometry.Manifold.MFDeriv.Basic
import ComplexFiberBundle.Geometry.PrincipalBundles.SectionProductTransitions

namespace NzLean.DifferentialGeometry.InvariantSplittingDescent

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.Arithmetic.AssociatedTau (SmoothPrincipal)
open NzLean.DifferentialGeometry.SectionProductTransitions
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, Associated bundles, line 1009.
   This is the smooth descent step for the real horizontal lifts in the
   product coordinates used in the proof of Lemma 2.31. The quotient,
   its projection and its section product charts are those of `SectionProductTransitions`. -/

universe u

variable {S G : ComplexManifold.{u}} [Group G.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]
  (D : SmoothPrincipal S G E P)

private theorem unitInTarget (t s : S.carrier)
    (hs : s ∈ (D.triv t).baseSet) :
    (s, (1 : G.carrier)) ∈ (D.triv t).target := by
  rw [(D.triv t).target_eq]
  exact ⟨hs, Set.mem_univ _⟩

/-- The identity section of a principal trivialization. Its domain
contains the point indexing the trivialization by `D.covers`. -/
def identitySection (t : S.carrier) : LocalSection D where
  dom := (D.triv t).baseSet
  open_dom := (D.triv t).open_baseSet
  sec := fun s => (D.triv t).toOpenPartialHomeomorph.symm (s, 1)
  over := by
    intro s hs
    let e := (D.triv t).toOpenPartialHomeomorph
    have h : (s, (1 : G.carrier)) ∈ e.target := unitInTarget D t s hs
    have hm : e.symm (s, 1) ∈ e.source := e.map_target h
    have hp : (e (e.symm (s, 1))).1 = D.projection (e.symm (s, 1)) := by
      apply (D.triv t).proj_toFun
      exact hm
    exact hp.symm.trans (congrArg Prod.fst (e.right_inv h))
  smooth := by
    intro s hs
    have hi : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,S.model) ∞
        (fun r : S.carrier => r) s := contMDiff_id s
    have hc : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞
        (fun _ : S.carrier => (1 : G.carrier)) s := contMDiffAt_const
    exact (D.inverse t (s, 1) (unitInTarget D t s hs)).comp s (hi.prodMk hc)

/-- Take the product of the two actual complex-manifold charts,
with the ordinary product of their vector spaces as coordinate space. -/
private def pairedChart (M N : ComplexManifold.{u})
    (z : M.carrier × N.carrier) :
    OpenPartialHomeomorph (M.carrier × N.carrier) (M.model × N.model) :=
  (chartAt M.model z.1).prod (chartAt N.model z.2)

private theorem memPairedChart (M N : ComplexManifold.{u})
    (z : M.carrier × N.carrier) : z ∈ (pairedChart M N z).source := by
  exact ⟨mem_chart_source M.model z.1, mem_chart_source N.model z.2⟩

variable (Y : ComplexManifold.{u})

/-- The smooth local representative map, retaining the tangent-coordinate
parameter as a free variable. -/
private theorem smoothRepresentative (i : LocalSection D)
    (z : S.carrier × Y.carrier) (hz : z.1 ∈ i.dom) (v : S.model) :
    ContMDiffAt
      (((𝓘(ℝ,S.model)).prod (𝓘(ℝ,Y.model))).prod (𝓘(ℝ,S.model)))
      (((𝓘(ℝ,E)).prod (𝓘(ℝ,Y.model))).prod (𝓘(ℝ,S.model))) ∞
      (fun w : (S.carrier × Y.carrier) × S.model =>
        ((i.sec w.1.1, w.1.2), w.2)) (z, v) := by
  let I := (𝓘(ℝ,S.model)).prod (𝓘(ℝ,Y.model))
  have hb : ContMDiffAt I 𝓘(ℝ,S.model) ∞
      (@Prod.fst S.carrier Y.carrier) z := contMDiff_fst z
  have hy : ContMDiffAt I 𝓘(ℝ,Y.model) ∞
      (@Prod.snd S.carrier Y.carrier) z := contMDiff_snd z
  have hp : ContMDiffAt (I.prod (𝓘(ℝ,S.model))) I ∞
      (@Prod.fst (S.carrier × Y.carrier) S.model) (z, v) :=
    contMDiff_fst (z, v)
  have hv : ContMDiffAt (I.prod (𝓘(ℝ,S.model))) 𝓘(ℝ,S.model) ∞
      (@Prod.snd (S.carrier × Y.carrier) S.model) (z, v) :=
    contMDiff_snd (z, v)
  have h := ((i.smooth z.1 hz).comp z hb).prodMk hy
  exact (h.comp (z, v) hp).prodMk hv

variable [MulAction G.carrier Y.carrier]

/-- The product atlas on the balanced quotient. The distinguished chart
at x uses the principal trivialization centered at f(x). All local
sections contribute charts to the atlas. -/
abbrev quotientAtlas (L : HolomorphicGroup G) (A : HolAction G Y) :
    ChartedSpace (S.model × Y.model) (Associated D Y) :=
  { atlas := {e | ∃ (i : LocalSection D) (z : S.carrier × Y.carrier),
        e = (productChart D Y L A i).trans (pairedChart S Y z)}
    chartAt := fun x =>
      let e := productChart D Y L A (identitySection D (bundleBase D Y x))
      e.trans (pairedChart S Y (e x))
    mem_chart_source := by
      intro x
      refine Quotient.inductionOn x ?_
      intro a
      let i := identitySection D (D.projection a.1)
      let e := productChart D Y L A i
      have he : q D Y a ∈ e.source := D.covers (D.projection a.1)
      exact ⟨he, memPairedChart S Y (e (q D Y a))⟩
    chart_mem_atlas := by
      intro x
      let i := identitySection D (bundleBase D Y x)
      exact ⟨i, productChart D Y L A i x, rfl⟩ }

/-- The fiber of the real linear-map bundle Hom(f*TS, TX). -/
abbrev LiftAt (L : HolomorphicGroup G) (A : HolAction G Y)
    (x : Associated D Y) :=
  letI : ChartedSpace (S.model × Y.model) (Associated D Y) :=
    quotientAtlas D Y L A
  TangentSpace 𝓘(ℝ,S.model) (bundleBase D Y x) →ₗ[ℝ]
    TangentSpace 𝓘(ℝ,S.model × Y.model) x

variable (L : HolomorphicGroup G) (A : HolAction G Y)

/-- The real manifold differential of the associated bundle projection. -/
def projectionDerivative (x : Associated D Y) :=
  letI : ChartedSpace (S.model × Y.model) (Associated D Y) :=
    quotientAtlas D Y L A
  mfderiv 𝓘(ℝ,S.model × Y.model) 𝓘(ℝ,S.model) (bundleBase D Y) x

/-- Tangent-chart coordinates of evaluation at a varying point x'.
The input v is expressed in the fixed base chart centered at f(x).
The differential of its inverse supplies the actual input vector at
f(x'). The output records both the foot point and the vector in the
fixed tangent chart centered at x. -/
def tangentCoordinates (x x' : Associated D Y) (K : LiftAt D Y L A x')
    (v : S.model) : (S.model × Y.model) × (S.model × Y.model) :=
  letI : ChartedSpace (S.model × Y.model) (Associated D Y) :=
    quotientAtlas D Y L A
  let b := chartAt S.model (bundleBase D Y x)
  let c := chartAt (S.model × Y.model) x
  let v' : S.model := mfderiv 𝓘(ℝ,S.model) 𝓘(ℝ,S.model)
    b.symm (b (bundleBase D Y x')) v
  (c x', mfderiv 𝓘(ℝ,S.model × Y.model) 𝓘(ℝ,S.model × Y.model) c x' (K v'))

/-- Joint smoothness on the pullback of TS to P × Y, tested in the
base tangent trivialization and the output tangent chart. -/
def SmoothOnRepresentatives
    (F : (a : P × Y.carrier) → LiftAt D Y L A (q D Y a)) : Prop :=
  ∀ (a : P × Y.carrier) (v : S.model),
    ContMDiffAt
      (((𝓘(ℝ,E)).prod (𝓘(ℝ,Y.model))).prod (𝓘(ℝ,S.model)))
      𝓘(ℝ,(S.model × Y.model) × (S.model × Y.model)) ∞
      (fun w : (P × Y.carrier) × S.model =>
        tangentCoordinates D Y L A (q D Y a) (q D Y w.1) (F w.1) w.2)
      (a, v)

/-- The coordinate smoothness criterion for evaluation f*TS → TX.
The source coordinates are the section product coordinates on X and
ordinary tangent coordinates on S. The identity sections above ensure
that these tests cover every point of X. -/
def SmoothOnBundle
    (H : (x : Associated D Y) → LiftAt D Y L A x) : Prop :=
  ∀ (x : Associated D Y) (i : LocalSection D), bundleBase D Y x ∈ i.dom →
    ∀ v : S.model,
      ContMDiffAt
        (((𝓘(ℝ,S.model)).prod (𝓘(ℝ,Y.model))).prod (𝓘(ℝ,S.model)))
        𝓘(ℝ,(S.model × Y.model) × (S.model × Y.model)) ∞
        (fun w : (S.carrier × Y.carrier) × S.model =>
          tangentCoordinates D Y L A x (sectionPoint D Y i w.1)
            (H (sectionPoint D Y i w.1)) w.2)
        (productChart D Y L A i x, v)

/-- The section representative of a product coordinate represents the
original quotient point. The orbit witness is the group coordinate in
the section frame. -/
private theorem sectionRepresentative (i : LocalSection D) (x : Associated D Y)
    (hx : bundleBase D Y x ∈ i.dom) :
    (productChart D Y L A i x).1 ∈ i.dom ∧
      sectionPoint D Y i (productChart D Y L A i x) = x := by
  revert hx
  refine Quotient.inductionOn x ?_
  intro a ha
  have h : D.projection a.1 ∈ i.dom := ha
  have hi : SectionFacts D Y L A i :=
    (smoothFiberwiseBiholomorphicTransitions D Y L A i i).2.1
  change (productChart D Y L A i (q D Y a)).1 ∈ i.dom ∧
    sectionPoint D Y i (productChart D Y L A i (q D Y a)) = q D Y a
  rw [(hi.2.2.2.1 a h).1]
  refine ⟨h, ?_⟩
  change Quotient.mk (orbits D Y)
      (i.sec (D.projection a.1), groupCoordinate D i a.1 • a.2) =
    Quotient.mk (orbits D Y) a
  apply Quotient.sound
  exact ⟨groupCoordinate D i a.1, (hi.1 a.1 h).1, rfl⟩

/-- Composing the jointly smooth family with the local right inverse
of the quotient proves smoothness in each section product chart. -/
private theorem smoothOfPullback
    (H : (x : Associated D Y) → LiftAt D Y L A x)
    (hs : SmoothOnRepresentatives D Y L A (fun a => H (q D Y a))) :
    SmoothOnBundle D Y L A H := by
  intro x i hx v
  let z := productChart D Y L A i x
  obtain ⟨hz, he⟩ := sectionRepresentative D Y L A i x hx
  have hq : q D Y (i.sec z.1, z.2) = x := he
  have h := hs (i.sec z.1, z.2) v
  rw [hq] at h
  exact h.comp (z, v) (smoothRepresentative D Y i z hz v)

/-- A jointly smooth, fiberwise real-linear right inverse of Df on
representatives descends uniquely precisely when it is invariant under
the diagonal right action. Tangent spaces reduce to their real models,
so equalities over equal quotient points need no explicit casts. -/
theorem smoothSplittingIffInvariant
    (F : (a : P × Y.carrier) → LiftAt D Y L A (q D Y a))
    (hSmooth : SmoothOnRepresentatives D Y L A F)
    (hSplit : ∀ (a : P × Y.carrier)
      (v : TangentSpace 𝓘(ℝ,S.model) (D.projection a.1)),
      projectionDerivative D Y L A (q D Y a) (F a v) = v) :
    (∃! H : ((x : Associated D Y) → LiftAt D Y L A x),
      SmoothOnBundle D Y L A H ∧
      (∀ (x : Associated D Y)
        (v : TangentSpace 𝓘(ℝ,S.model) (bundleBase D Y x)),
        projectionDerivative D Y L A x (H x v) = v) ∧
      (∀ (a : P × Y.carrier)
        (v : TangentSpace 𝓘(ℝ,S.model) (D.projection a.1)),
        H (q D Y a) v = F a v)) ↔
    ∀ (p : P) (y : Y.carrier) (g : G.carrier)
      (v : TangentSpace 𝓘(ℝ,S.model) (D.projection p)),
      F (D.right p g, g⁻¹ • y) v = F (p, y) v := by
  constructor
  · rintro ⟨H, ⟨_, _, hval⟩, _⟩ p y g v
    let i := identitySection D (D.projection p)
    have hq := (smoothFiberwiseBiholomorphicTransitions D Y L A i i).1
      p g (g⁻¹ • y)
    rw [← mul_smul, mul_inv_cancel, one_smul] at hq
    let value : Associated D Y → S.model × Y.model := fun x => H x v
    exact (hval (D.right p g, g⁻¹ • y) v).symm.trans
      ((congrArg value hq).trans (hval (p, y) v))
  · intro hInv
    -- Descend the entire linear map, retaining real-linearity.
    let U : P × Y.carrier → (S.model →ₗ[ℝ] (S.model × Y.model)) :=
      fun a => F a
    have hU : ∀ a b : P × Y.carrier, (orbits D Y).r a b → U a = U b := by
      rintro ⟨p, y⟩ ⟨p', y'⟩ h
      change ∃ g : G.carrier, D.right p g = p' ∧ y = g • y' at h
      obtain ⟨g, hp, hy⟩ := h
      have hy' : g⁻¹ • y = y' := by
        rw [hy, ← mul_smul, inv_mul_cancel, one_smul]
      rw [← hp, ← hy']
      apply LinearMap.ext
      intro v
      exact (hInv p y g v).symm
    let B : Associated D Y → (S.model →ₗ[ℝ] (S.model × Y.model)) :=
      Quotient.lift U hU
    let H : (x : Associated D Y) → LiftAt D Y L A x := fun x => B x
    refine ⟨H, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact smoothOfPullback D Y L A H hSmooth
    · intro x
      refine Quotient.inductionOn x ?_
      intro a v
      exact hSplit a v
    · intro a v
      rfl
    · intro K hK
      funext x
      refine Quotient.inductionOn x ?_
      intro a
      apply LinearMap.ext
      intro v
      exact hK.2.2 a v

end

end NzLean.DifferentialGeometry.InvariantSplittingDescent
