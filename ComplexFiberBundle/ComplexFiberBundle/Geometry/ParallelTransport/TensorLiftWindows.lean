import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalEvolutionWindows

/-!
# Finite chart chains in the real trivialization and tensor presentation

The integrability field in ComplexBundle is vanishing of the vertical
Nijenhuis tensor. Each P.chart is a real smooth chart for the projection.
The theorem yields real chart chains unconditionally and characterizes
the genuine fiber-holomorphic refinement for each individual lifted arc
using the fiberwise chart condition of §2. -/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace NzLean.HolomorphicConnections.RealBundleTransport
open Definition310 (timeInterval)
open HorizontalChain

universe u

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ, TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ, Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ, Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}

/-- An adapted coordinate pair (s,z). The base coordinate is compatible
with the complex atlas. The total coordinate and its inverse are smooth
in the real atlas, the first coordinate is the projection, and the vertical
coordinate intertwines the given J with multiplication by I.

The source is an arbitrary open chart domain. In particular it need not
be contained in the source of any single bundle trivialization. -/
structure VerticalComplexChart (P : ComplexBundle n m Y f) where
  base : OpenPartialHomeomorph S (Coord n)
  total : OpenPartialHomeomorph X (TotalModel n m)
  base_source : ∀ x ∈ total.source, f x ∈ base.source
  projection : ∀ x ∈ total.source, (total x).1 = base (f x)
  base_changes : ∀ (s y : S), y ∈ base.source →
    y ∈ (chartAt (Coord n) s).source →
    DifferentiableAt ℂ (fun z => chartAt (Coord n) s (base.symm z)) (base y) ∧
    DifferentiableAt ℂ (fun z => base ((chartAt (Coord n) s).symm z))
      (chartAt (Coord n) s y)
  smooth_coordinates : ∀ x ∈ total.source,
    ContDiffAt ℝ ∞ (fun z => total ((chartAt (TotalModel n m) x).symm z))
      (chartAt (TotalModel n m) x x) ∧
    ContDiffAt ℝ ∞ (fun z => chartAt (TotalModel n m) x (total.symm z))
      (total x)
  vertical_complex : ∀ (i : S × Y) (x : X), x ∈ (P.chart i).source →
    x ∈ total.source → ∀ a : Coord m,
      let T := transitionD (P.chart i) total x
      T (0,P.J i (P.chart i x) a) = (0,Complex.I • (T (0,a)).2)

private def response (A : OneZeroConnection P) (i : S × Y)
    (p : TotalModel n m × Coord n) := A.coeff i p.1 (velocityPair n p.2)

private theorem responseSmooth (A : OneZeroConnection P) (i : S × Y) :
    ContDiffOn ℝ ∞ (response A i) ((P.chart i).target ×ˢ univ) := by
  let e := P.chart i
  have hc : ContDiffOn ℝ ∞ (A.coeff i) e.target := by
    intro z hz
    have h := A.smooth i (e.symm z) (e.map_target hz)
    change ContDiffAt ℝ ∞ (A.coeff i) (e (e.symm z)) at h
    rw [e.right_inv hz] at h
    exact h.contDiffWithinAt
  let eval := fun p : LiftMatrix n m × (Coord n × Coord n) => p.1 p.2
  have he : ContDiff ℂ ∞ eval := contDiff_fst.clm_apply contDiff_snd
  have her : ContDiff ℝ ∞ eval := he.restrict_scalars ℝ
  have h1 : ContDiffOn ℝ ∞ (fun p : TotalModel n m × Coord n => A.coeff i p.1)
      (e.target ×ˢ univ) :=
    hc.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have h2 : ContDiff ℝ ∞ (fun p : TotalModel n m × Coord n => velocityPair n p.2) :=
    (velocityPair n).contDiff.comp contDiff_snd
  exact (show ContDiffOn ℝ ∞ eval univ from her.contDiffOn).comp
    (h1.prodMk h2.contDiffOn) (fun _ _ => mem_univ _)


/-- The real sum of the two conjugate lifts in product coordinates. -/
def productSystem (A : OneZeroConnection P) : System (S × Y) (Coord n) (TotalModel n m) f where
  base := fun i => chartAt (Coord n) i.1
  chart := P.chart
  covers := P.covers
  liesOver := fun i x hx => P.patch_in i.1 ((P.chart_source i x).mp hx).1
  response := response A
  smooth := responseSmooth A

theorem horizontal_productSystem (A : OneZeroConnection P)
    (γ : ℝ → S) (D : Set ℝ) (c : ℝ → X) :
    Horizontal (productSystem A) γ D c ↔ IsHorizontalOn A γ D c :=
  (horizontal_iff A γ D c).symm

/-- The chain condition includes the neighborhood inclusions and all
mixed partials. Its ODE is exactly the prescribed-time lifting equation. -/
def AdaptedChain (A : OneZeroConnection P) (γ : ℝ → S) (h : ℝ → X) (a b : ℝ) : Prop :=
  Chain (fun O => ∃ c : VerticalComplexChart P, c.total.source = O)
    (productSystem A) γ h a b

/-- Every complete (1,0)-connection has real finite chains. Along a given
lift they can be refined to charts for J exactly when such coordinates
exist at each point of the lifted segment. -/
theorem tensorLiftWindows (A : OneZeroConnection P) (hc : CompleteConnection A)
    (γ : ℝ → S) (hg : SmoothBase n γ) (a b : ℝ) (ha : a ∈ timeInterval)
    (hb : b ∈ timeInterval) (x : X) (hx : f x = γ a) :
    ∃ h : ℝ → X, h a = x ∧ SmoothTotal P h ∧ IsHorizontalOn A γ timeInterval h ∧
      (∀ c, c a = x → IsHorizontalOn A γ timeInterval c → Set.EqOn c h timeInterval) ∧
      Chain (fun O => ∃ i, (P.chart i).source = O) (productSystem A) γ h a b ∧
      (AdaptedChain A γ h a b ↔
        ∀ t ∈ uIcc a b, ∃ c : VerticalComplexChart P, h t ∈ c.total.source) := by
  obtain ⟨ex,un⟩ := horizontalLiftThroughAnyTimeOnComplexBundle P A hc γ hg
  obtain ⟨h,h0,hs,hh⟩ := ex a ha x hx
  have sp : SmoothPath (productSystem A) γ := ⟨hg.1,fun i => hg.2 i.1⟩
  have pt : PrescribedTime (productSystem A) γ := by
    intro s hs y hy
    obtain ⟨c, he, sm, hor⟩ := ex s hs y hy
    exact ⟨c,he,sm,(horizontal_productSystem A γ _ c).mpr hor⟩
  have eq := fun (U : Set X → Prop) =>
    chain_iff_cover (U := U) sp pt ((horizontal_productSystem A γ _ h).mpr hh) ha hb
  refine ⟨h,h0,hs,hh,?_,(eq _).mpr ?_,?_⟩
  · intro c he hch
    exact un timeInterval Subset.rfl (convex_Icc _ _) c h hch hh a ha (he.trans h0.symm)
  · intro u _
    obtain ⟨i,hi⟩ := P.covers (h u)
    exact ⟨(P.chart i).source,(P.chart i).open_source,hi,i,rfl⟩
  · unfold AdaptedChain
    rw [eq]
    constructor
    · intro cover u hu
      obtain ⟨_,_,hu',c,rfl⟩ := cover u hu
      exact ⟨c,hu'⟩
    · intro cover u hu
      obtain ⟨c,hu'⟩ := cover u hu
      exact ⟨c.total.source,c.total.open_source,hu',c,rfl⟩

end NzLean.HolomorphicConnections.RealBundleTransport
end
