import ComplexFiberBundle.Geometry.HodgeVariation.TotalHodgeDifferential


noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)


open SmoothModel Isom
namespace Relative

variable {A genus L} (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type w} (c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ)




variable (m : Identified ss R)
    (F : Total ss R ≃ DifferentialModuli.SmoothPart L (curveCoordinates A))

abbrev AtlasChart (s : S) := GeometricChart (actualPlots ss R s)

def place (s : S) (C : AtlasChart ss R s) : C.D.Pts → Total ss R :=
  put ss R m s ∘ C.c

/-- The forward and inverse germs are computed in the two geometric
quotient atlases. In particular the inverse is the global inverse
viewed in ordinary projective coordinates. -/
def SmoothEquivalence : Prop :=
  ∀ (s : S) (C : AtlasChart ss R s) (x : C.D.Pts)
    (B : QuotientChart L (curveCoordinates A)) (y : B.D.Pts),
    chartPoint B y = F (place ss R m s C x) →
    ∃ (J : Coord C.D.dim → Coord B.D.dim) (I : Coord B.D.dim → Coord C.D.dim),
      J x.val = y.val ∧ I y.val = x.val ∧
      ContDiffAt ℝ ∞ J x.val ∧ ContDiffAt ℝ ∞ I y.val ∧
      Function.Bijective (fderiv ℝ J x.val) ∧
      (∀ᶠ z in 𝓝 x.val, ∃ (u : C.D.Pts) (v : B.D.Pts),
        u.val = z ∧ v.val = J z ∧ F (place ss R m s C u) = chartPoint B v) ∧
      ∀ᶠ z in 𝓝 y.val, ∃ (v : B.D.Pts) (u : C.D.Pts),
        v.val = z ∧ u.val = I z ∧ F.symm (chartPoint B v) = place ss R m s C u

theorem smooth_both
    (U : ∀ s, Actual ss R s ≃ Part L A (R s).N.domain)
    (hU : ∀ s, SmoothInCharts (U s) (actualPlots ss R s))
    (he : ∀ s z, F (put ss R m s z) = (U s z).val) :
    SmoothEquivalence ss R m F := by
  intro s C x B y h
  obtain ⟨J,I,hJ,hI,dJ,dI,b,eJ,eI⟩ := hU s C x B y (h.trans (he s _))
  refine ⟨J,I,hJ,hI,dJ,dI,b,?_,?_⟩
  · filter_upwards [eJ] with z hz
    obtain ⟨u,v,hu,hv,ev⟩ := hz
    exact ⟨u,v,hu,hv,(he s _).trans ev⟩
  · filter_upwards [eI] with z hz
    obtain ⟨v,u,hv,hu,eu⟩ := hz
    exact ⟨v,u,hv,hu,F.symm_apply_eq.mpr ((he s _).trans eu).symm⟩

/-- Chart overlaps of different marked sets use the full space of
deformations, including variations of both the bundle and the curve. -/
def SmoothChanges : Prop :=
  ∀ (s t : S) (C : AtlasChart ss R s) (D : AtlasChart ss R t)
    (x : C.D.Pts) (y : D.D.Pts), place ss R m s C x = place ss R m t D y →
    ∃ J : Coord C.D.dim → Coord D.D.dim,
      J x.val = y.val ∧ ContDiffAt ℝ ∞ J x.val ∧
      ∀ᶠ z in 𝓝 x.val, ∃ (u : C.D.Pts) (v : D.D.Pts),
        u.val = z ∧ v.val = J z ∧ place ss R m s C u = place ss R m t D v

theorem smooth_changes (hs : SmoothEquivalence ss R m F) : SmoothChanges ss R m := by
  intro s t C D x y h
  obtain ⟨B,b,hb⟩ := (F (place ss R m s C x)).property
  have hb' : chartPoint B b = F (place ss R m s C x) := Subtype.ext hb
  obtain ⟨J,_,hJ,_,dJ,_,_,eJ,_⟩ := hs s C x B b hb'
  obtain ⟨_,I,_,hI,_,dI,_,_,eI⟩ := hs t D y B b (hb'.trans (congrArg F h))
  have ht : Tendsto J (𝓝 x.val) (𝓝 b.val) := hJ ▸ dJ.continuousAt.tendsto
  have di : ContDiffAt ℝ ∞ I (J x.val) := hJ.symm ▸ dI
  refine ⟨I ∘ J,by rw [Function.comp_apply,hJ,hI],di.comp _ dJ,?_⟩
  filter_upwards [eJ,ht.eventually eI] with z hz hz'
  obtain ⟨u,a,hu,ha,ea⟩ := hz
  obtain ⟨a',v,ha',hv,ev⟩ := hz'
  have eaa : a' = a := Subtype.ext (ha'.trans ha.symm)
  subst a'
  refine ⟨u,v,hu,hv,?_⟩
  rw [← ea,F.symm_apply_apply] at ev
  exact ev

def SmoothAtlas : Prop :=
  let _ := naturalTopology ss R m
  (∀ x, ∃ (s : S) (C : AtlasChart ss R s), x ∈ range (place ss R m s C)) ∧
  (∀ s (C : AtlasChart ss R s), Topology.IsOpenEmbedding (place ss R m s C)) ∧
  SmoothChanges ss R m

theorem is_atlas
    (hs : SmoothEquivalence ss R m F)
    (hd : ∀ s z, ∃ C : AtlasChart ss R s, z ∈ range C.c)
    (hj : ∀ s, let _ := naturalTopology ss R m
               let _ := familyTopology (actualPlots ss R s)
               Topology.IsOpenEmbedding (put ss R m s)) :
    SmoothAtlas ss R m := by
  let _ := naturalTopology ss R m
  refine ⟨?_,?_,smooth_changes ss R m F hs⟩
  · intro x
    obtain ⟨C,a,ha⟩ := hd x.1 x.2.val
    exact ⟨x.1,C,a,(congrArg (put ss R m x.1) ha).trans (put_center ss R m x.1 x.2)⟩
  · intro s C
    let _ := familyTopology (actualPlots ss R s)
    exact (hj s).comp (chart_embedding C)

/-- The local products of the smooth bundle coincide over the same
open set, in the actual normalized holomorphic de Rham marking. -/
def Products : Prop :=
  let _ := naturalTopology ss R m
  ∀ s, let N := (R s).N
       let T := flatProduct N L
       ∃ (P : {x : Total ss R // x.1 ∈ N.domain} ≃ₜ
           (↥N.domain × FiberSpace L (curveCoordinates A) s))
         (Q : Part L A N.domain ≃ₜ (↥N.domain × FiberSpace L (curveCoordinates A) s)),
         Q.toEquiv = T.τ ∧ (∀ x, (P x).1.val = x.val.1) ∧
         ∀ x : {z : Total ss R // z.1 ∈ N.domain}, ∃ h : (F x.val).val.1 ∈ N.domain, P x = Q ⟨F x.val,h⟩

theorem products :
    let _ := naturalTopology ss R m
    ∀ (H : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A)),
      (∀ x, (H x).val.1 = x.1) → Products ss R m H.toEquiv := by
  let _ := naturalTopology ss R m
  intro top H hH s N T
  obtain ⟨Q,hQ⟩ := marked_homeomorphism N L
  let E : {x : Total ss R // x.1 ∈ N.domain} ≃ Part L A N.domain :=
    H.toEquiv.subtypeEquiv (fun x => by change x.1 ∈ N.domain ↔ (H x).val.1 ∈ N.domain; rw [hH])
  let e' : {x : Total ss R // x.1 ∈ N.domain} ≃ₜ Part L A N.domain :=
    ⟨E,continuous_iff_continuousAt.mpr (fun _ => tendsto_subtype_rng.mpr
      ((H.continuous.comp continuous_subtype_val).continuousAt)),
      continuous_iff_continuousAt.mpr (fun _ => tendsto_subtype_rng.mpr
      ((H.symm.continuous.comp continuous_subtype_val).continuousAt))⟩
  refine ⟨e'.trans Q,Q,hQ,?_,fun x => ⟨(E x).property,rfl⟩⟩
  intro x
  change (Q.toEquiv (E x)).1.val = x.val.1
  rw [hQ]
  exact (T.base_eq (E x)).trans (hH x.val)

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
