import ComplexFiberBundle.Geometry.PeriodMaps.SmoothCurveAtlas
import ComplexFiberBundle.Geometry.PeriodMaps.CharacterQuotientFiberCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter
universe u v w
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]


/-- Nonzero complex scalars written additively when used as coefficients. -/
abbrev UnitsA := Additive ℂˣ
abbrev Char (X : Type u) [TopologicalSpace X] := IntegralH1 X →+ UnitsA
abbrev Periods (X : Type u) [TopologicalSpace X] := IntegralH1 X →+ ℂ
abbrev Lattice (X : Type u) [TopologicalSpace X] := IntegralH1 X →+ ℤ

/-- A basis in every fiber of a flat line gives scalar transport on paths.
Composition is encoded on the three faces of every singular triangle.
No continuity of the chosen bases is required. -/
abbrev FramedLine (X : Type u) [TopologicalSpace X] := PathQuotient X →+ UnitsA

def gauge (L M : FramedLine X) : Prop :=
  ∃ u : X → UnitsA, ∀ p : C(I,X), L (pathClass p) =
    M (pathClass p) - u (p 1) + u (p 0)

def gaugeSetoid (X : Type u) [TopologicalSpace X] : Setoid (FramedLine X) where
  r := gauge
  iseqv := by
    refine ⟨fun L => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro L M ⟨u,h⟩
      refine ⟨-u, fun p => ?_⟩
      rw [h]
      simp only [Pi.neg_apply]
      abel
    · rintro L M N ⟨u,h⟩ ⟨v,k⟩
      refine ⟨u + v, fun p => ?_⟩
      rw [h,k]
      simp only [Pi.add_apply]
      abel

/-- Isomorphism classes of flat lines in transport coordinates. -/
abbrev DeRham (X : Type u) [TopologicalSpace X] := Quotient (gaugeSetoid X)

def line (L : FramedLine X) : DeRham X := Quotient.mk _ L

def monodromy : DeRham X → Char X :=
  Quotient.lift (fun L => L.comp (endpointBoundary X).ker.subtype) (by
    intro L M h
    obtain ⟨u,hu⟩ := h
    exact AddMonoidHom.ext (eq_on_integralH1 L M u hu))

theorem monodromy_line (L : FramedLine X) (z : IntegralH1 X) :
    monodromy (line L) z = L z.val := rfl

/-- The frame in a contractible chart is computed by transport from its
center. The resulting transition scalars are locally constant. -/
def LocalFrames (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (U : X → Set X) (w : X → X → PathQuotient X),
    (∀ x, IsOpen (U x) ∧ x ∈ U x ∧ IsPathPrimitive (U x) (w x)) ∧
    ∀ x y p, p ∈ U x → p ∈ U y →
      ∀ᶠ q in 𝓝 p, w x q - w y q = w x p - w y p

theorem localFrames (h : HasLocalContractions X) : LocalFrames X := by
  have hh (x : X) : ∃ U : Set X, ∃ w, IsOpen U ∧ x ∈ U ∧ IsPathPrimitive U w := by
    obtain ⟨U,ho,hx,H,h0,h1,_⟩ := h x Set.univ isOpen_univ (Set.mem_univ x)
    obtain ⟨w,hw⟩ := primitive_of_contraction H (fun a b => (h0 a).trans (h0 b).symm) h1
    exact ⟨U,w,ho,hx,hw⟩
  choose U w hw using hh
  exact ⟨U,w,hw,fun x y p hp hq => primitive_difference_near h (hw x).1
    (hw y).1 (hw x).2.2 (hw y).2.2 p hp hq⟩

theorem frame_formula {U : Set X} {w : X → PathQuotient X} (h : IsPathPrimitive U w)
    (L : FramedLine X) (p : C(I,X)) (hp : ∀ t, p t ∈ U) :
    L (pathClass p) = L (w (p 1)) - L (w (p 0)) := by
  rw [h p hp,map_sub]

/-- A choice of chains from a basepoint, with no global regularity requested. -/
structure Anchors (X : Type u) [TopologicalSpace X] where
  base : X
  u : X → PathQuotient X
  ends : ∀ x, endpointBoundary X (u x) = FreeAbelianGroup.of x - FreeAbelianGroup.of base

theorem anchors [ConnectedSpace X] (h : HasLocalContractions X) : Nonempty (Anchors X) := by
  classical
  obtain ⟨b⟩ := (inferInstance : Nonempty X)
  let R (x y : X) := ∃ v, endpointBoundary X v = FreeAbelianGroup.of y - FreeAbelianGroup.of x
  have hr (x : X) : R b x := by
    refine isPreconnected_univ.induction₂ R ?_ ?_ ?_ (Set.mem_univ b) (Set.mem_univ x)
    · intro y _
      obtain ⟨V,ho,hy,H,h0,h1,_⟩ := h y Set.univ isOpen_univ (Set.mem_univ y)
      filter_upwards [(ho.eventually_mem hy).filter_mono nhdsWithin_le_nhds] with z hz
      let p : C(I,X) := ⟨fun t => H (t,⟨z,hz⟩),by fun_prop⟩
      refine ⟨pathClass p, ?_⟩
      rw [endpointBoundary_pathClass]
      exact congrArg₂ (· - ·) (congrArg FreeAbelianGroup.of (h1 ⟨z,hz⟩))
        (congrArg FreeAbelianGroup.of (h0 ⟨z,hz⟩))
    · rintro a b c _ _ _ ⟨v,hv⟩ ⟨w,hw⟩
      exact ⟨v+w, by rw [map_add,hv,hw]; abel⟩
    · rintro a b _ _ ⟨v,hv⟩
      exact ⟨-v,by rw [map_neg,hv,neg_sub]⟩
  choose u hu using hr
  exact ⟨⟨b,u,hu⟩⟩

namespace Anchors
variable (a : Anchors X)

def correct : PathQuotient X →+ PathQuotient X :=
  AddMonoidHom.id _ - (FreeAbelianGroup.lift a.u).comp (endpointBoundary X)

theorem correct_path (p : C(I,X)) :
    a.correct (pathClass p) = pathClass p - (a.u (p 1) - a.u (p 0)) := by
  simp only [correct,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
    endpointBoundary_pathClass,map_sub,FreeAbelianGroup.lift_apply_of]

theorem cycle (z : PathQuotient X) : endpointBoundary X (a.correct z) = 0 := by
  have he : (endpointBoundary X).comp a.correct = 0 := by
    apply pathQuotient_ext
    intro p
    rw [AddMonoidHom.comp_apply,correct_path,map_sub,map_sub,a.ends,a.ends,
      endpointBoundary_pathClass,AddMonoidHom.zero_apply]
    abel
  exact DFunLike.congr_fun he z

def retract : PathQuotient X →+ IntegralH1 X :=
  a.correct.codRestrict _ (fun z => a.cycle z)

theorem fixed (z : IntegralH1 X) : a.retract z.val = z := by
  apply Subtype.ext
  change z.val - (FreeAbelianGroup.lift a.u) (endpointBoundary X z.val) = z.val
  rw [show endpointBoundary X z.val = 0 from z.property,map_zero,sub_zero]

def construct (χ : Char X) : FramedLine X := χ.comp a.retract

theorem recover (χ : Char X) : monodromy (line (a.construct χ)) = χ := by
  apply AddMonoidHom.ext
  intro z
  change χ (a.retract z.val) = χ z
  rw [fixed]

theorem reconstruct (L : FramedLine X) :
    line (a.construct (monodromy (line L))) = line L := by
  apply Quotient.sound
  refine ⟨fun x => L (a.u x),fun p => ?_⟩
  change L (a.correct (pathClass p)) = _
  rw [correct_path,map_sub,map_sub]
  abel

def holonomyEquiv : DeRham X ≃ Char X where
  toFun := monodromy
  invFun χ := line (a.construct χ)
  left_inv := by
    intro x
    exact Quotient.inductionOn x fun L => a.reconstruct L
  right_inv := a.recover

end Anchors

end

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
