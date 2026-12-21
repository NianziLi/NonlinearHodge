import NonlinearBKNMorphism.Geometry.Correspondence.RechartMetric
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixReduction

/-!
# Replacing the fiber model of a reductive presentation

Conjugation by the identity between the two atlases preserves the
action on the underlying fiber and the metric stabilizer. The group
and monodromy representation are unchanged.
-/

noncomputable section
namespace NonlinearBKNMorphism.Rechart

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Graphs.Suspension.PathCover CategoryTheory
open Filter Set
open scoped Manifold ContDiff Topology
universe u
set_option maxHeartbeats 950000
attribute [local instance] structureAction tensorAction

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃L[ℂ] L.Y.model)

local notation "Y'" => space L.Y b
local notation "X" => L.Y.carrier
local notation "X'" => ComplexManifold.carrier (space L.Y b)
local notation "V" => L.Y.model
local notation "W" => ComplexManifold.model (space L.Y b)
local notation "J" => 𝓘(ℂ,V)
local notation "Q" => 𝓘(ℂ,W)
local notation "M" => model L.Y b

def action : L.G.Points →* Aut (Y') := (iso L.Y b).conjAut.toMonoidHom.comp L.action

theorem action_apply (a : L.G.Points) (y : X') :
    evalAut (Y') (action L b a) y = forward L.Y b (L.act a (back L.Y b y)) := by
  change evalAut (Y') ((iso L.Y b).conjAut (L.action a)) y =
    forward L.Y b (evalAut L.Y (L.action a) (back L.Y b y))
  cases L.action a
  rfl

theorem action_hol : HolomorphicAction L.G (Y') (action L b) := by
  intro d U ho g y hg hy
  have h₁ := (back_diff L.Y b).comp_mdifferentiableOn hy
  have h₂ := L.holomorphic d U ho g (back L.Y b ∘ y) hg h₁
  exact ((forward_diff L.Y b).comp_mdifferentiableOn h₂).congr
    (fun z _ => action_apply L b (g z) (y z))

theorem action_jac (a : L.G.Points) (y : X') (u : W) :
    M (SuspendedMetric.jac (Y') (evalAut (Y') (action L b a)) y u) =
      SuspendedMetric.jac L.Y (L.act a) (back L.Y b y) (M u) := by
  let f := evalAut (Y') (action L b a)
  have hf : MDifferentiable Q Q f :=
    (show ComplexManifold.HolomorphicMap (Y') (Y') from (action L b a).asIso.hom).holomorphic
  have ha : MDifferentiable J J (L.act a) := actionHol L a
  have e : back L.Y b ∘ f = L.act a ∘ back L.Y b :=
    funext fun z => congrArg (back L.Y b) (action_apply L b a z)
  have hd := mfderiv_comp y (back_diff L.Y b _) (hf y)
  rw [e,mfderiv_comp y (ha _) (back_diff L.Y b y)] at hd
  refine (back_jac L.Y b (f y) (mfderiv Q Q f y u)).symm.trans ?_
  refine (DFunLike.congr_fun hd.symm u).trans ?_
  exact congrArg (SuspendedMetric.jac L.Y (L.act a) (back L.Y b y)) (back_jac L.Y b y u)

theorem metric_stabilizer (g : SuspendedMetric.Tensor L.Y) :
    metricStabilizer L.G (Y') (action L b) (metric L.Y b g) =
      metricStabilizer L.G L.Y L.action g := by
  ext a
  have he (y : X') (u v : W) :
      (metric L.Y b g).eval (evalAut (Y') (action L b a) y,
        SuspendedMetric.jac (Y') (evalAut (Y') (action L b a)) y u,
        SuspendedMetric.jac (Y') (evalAut (Y') (action L b a)) y v) =
      g.eval (L.act a (back L.Y b y),
        SuspendedMetric.jac L.Y (L.act a) (back L.Y b y) (M u),
        SuspendedMetric.jac L.Y (L.act a) (back L.Y b y) (M v)) :=
    congrArg g.eval (Prod.ext (congrArg (back L.Y b) (action_apply L b a y))
      (Prod.ext (action_jac L b a y u) (action_jac L b a y v)))
  constructor
  · intro h y u v
    obtain ⟨x,rfl⟩ := (M).surjective u
    obtain ⟨z,rfl⟩ := (M).surjective v
    exact (he (forward L.Y b y) x z).symm.trans (h _ x z)
  · intro h y u v
    exact (he y u v).trans (h _ _ _)

def presentation : ReductiveOfKahlerType K where
  Y := space L.Y b
  G := L.G
  connected := L.connected
  action := action L b
  faithful := (iso L.Y b).conjAut.injective.comp L.faithful
  holomorphic := action_hol L b
  hasMetric := by
    obtain ⟨g,hg,hk⟩ := L.hasMetric
    refine ⟨metric L.Y b g,kahler L.Y b g hg,?_⟩
    rwa [metric_stabilizer]
  ρ := L.ρ
  reductive := L.reductive

def toModel : FlatMorphism L (presentation L b) where
  ψ := ⟨forward L.Y b,forward_diff L.Y b⟩
  equivariant _ _ := (action_apply L b _ _).symm

def fromModel : FlatMorphism (presentation L b) L where
  ψ := ⟨back L.Y b,back_diff L.Y b⟩
  equivariant _ _ := congrArg (back L.Y b) (action_apply L b _ _)

def matrix (m : MatrixMetric L) : MatrixMetric (presentation L b) where
  form := metric L.Y b m.form
  kahler := kahler L.Y b m.form m.kahler
  compact := by
    refine (congrArg (presentation L b).G.CompactRealForm
      (sameStabilizer (presentation L b) (metric L.Y b m.form))).mpr ?_
    change L.G.CompactRealForm (metricStabilizer L.G (space L.Y b)
      (action L b) (metric L.Y b m.form))
    rw [metric_stabilizer,← sameStabilizer]
    exact m.compact

theorem admissible :
    IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) := by
  have h : L.G.Algebraic L.G (MonoidHom.id _) := by
    intro i
    exact ⟨MvPolynomial.X i,fun _ => (MvPolynomial.eval_X i).symm⟩
  exact ⟨⟨L.G,L.ρ,MonoidHom.id _,MonoidHom.id _,L.reductive,h,h,rfl,rfl,
    fun a y => (action_apply L b a (forward L.Y b y)).symm⟩,
    ⟨L.G,L.ρ,MonoidHom.id _,MonoidHom.id _,L.reductive,h,h,rfl,rfl,
      fun a y => congrArg (back L.Y b) (action_apply L b a y)⟩⟩

def totalEquiv : L.Total ≃ (presentation L b).Total where
  toFun := (toModel L b).onTotal
  invFun := (fromModel L b).onTotal
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv x := Quot.inductionOn x fun _ => rfl

theorem totalEquiv_projection (x : L.Total) :
    (presentation L b).projection (totalEquiv L b x) = L.projection x :=
  (toModel L b).overBase x

end NonlinearBKNMorphism.Rechart
