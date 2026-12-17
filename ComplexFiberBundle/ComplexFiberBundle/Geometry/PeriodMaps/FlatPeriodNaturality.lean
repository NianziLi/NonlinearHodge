import ComplexFiberBundle.Geometry.PeriodMaps.CharacterPeriodCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter
universe u v w
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]


/- Holomorphic variation in the horizontal local-system model. A family
of flat lines is locally represented by transport scalars holomorphic in
the parameter. The chosen frames in each fiber of the curve need not vary
continuously with the point of the curve. -/
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]

def HolLineAt (L : E → DeRham X) (x : E) : Prop :=
  ∃ G : E → FramedLine X, (∀ᶠ y in 𝓝 x, line (G y) = L y) ∧
    ∀ z : PathQuotient X, DifferentiableAt ℂ (fun y => value (G y z)) x

def HolTorusAt (P : E → Torus X) (x : E) : Prop :=
  ∃ v : E → Periods X, (∀ᶠ y in 𝓝 x, reduce (v y) = P y) ∧
    ∀ z, DifferentiableAt ℂ (fun y => v y z) x

def HolCharacterAt (χ : E → Char X) (x : E) : Prop :=
  ∀ z, DifferentiableAt ℂ (fun y => value (χ y z)) x

theorem hol_line (a : Anchors X) (L : E → DeRham X) (x : E) :
    HolLineAt L x ↔ HolCharacterAt (fun y => monodromy (L y)) x := by
  constructor
  · rintro ⟨G,hG,h⟩ z
    apply (h z.val).congr_of_eventuallyEq
    filter_upwards [hG] with y hy
    rw [←hy]
    rfl
  · intro h
    let G (y : E) := a.construct (monodromy (L y))
    refine ⟨G,Eventually.of_forall fun y => a.holonomyEquiv.left_inv (L y),?_⟩
    exact fun z => h (a.retract z)

theorem hol_torus (b : Mark X) (P : E → Torus X) (x : E) :
    HolTorusAt P x ↔ HolCharacterAt (fun y => torusCharacter (P y)) x := by
  constructor
  · rintro ⟨v,hv,h⟩ z
    have h' : DifferentiableAt ℂ (fun y => Complex.exp (turn * v y z)) x :=
      ((h z).const_mul turn).cexp
    apply h'.congr_of_eventuallyEq
    filter_upwards [hv] with y hy
    rw [←hy]
    rfl
  · intro h
    let χ y := torusCharacter (P y)
    refine ⟨fun y => b.lift (χ x) (χ y),Eventually.of_forall ?_,b.holomorphic_lift χ x h⟩
    exact fun y => torusCharacter_inj (b.exp_lift _ _)

/-- The comparison map does not use the auxiliary choices on monodromy. -/
def fiberIso (a : Anchors X) (b : Mark X) : Torus X ≃ DeRham X :=
  b.chartEquiv.trans a.holonomyEquiv.symm

theorem fiber_formula (a : Anchors X) (b : Mark X) (P : Torus X) :
    monodromy (fiberIso a b P) = torusCharacter P :=
  a.holonomyEquiv.apply_symm_apply _

theorem fiber_holomorphic (a : Anchors X) (b : Mark X) (P : E → Torus X) (x : E) :
    HolLineAt (fun y => fiberIso a b (P y)) x ↔ HolTorusAt P x := by
  rw [hol_line a,hol_torus b]
  simp_rw [fiber_formula]

variable {Y : Type v} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]

/-- Functoriality of the singular model used for integral periods. -/
def chains (f : C(X,Y)) : PathQuotient X →+ PathQuotient Y :=
  descendPaths (fun p => pathClass (f.comp p)) (fun simplex => faceRelation (f.comp simplex))

theorem chains_apply (f : C(X,Y)) (p : C(I,X)) :
    chains f (pathClass p) = pathClass (f.comp p) :=
  descendPaths_pathClass _ _ _

theorem chains_boundary (f : C(X,Y)) :
    (endpointBoundary Y).comp (chains f) =
      (FreeAbelianGroup.lift (fun x => FreeAbelianGroup.of (f x))).comp (endpointBoundary X) := by
  apply pathQuotient_ext
  intro p
  simp only [AddMonoidHom.comp_apply,chains_apply,endpointBoundary_pathClass,map_sub,
    FreeAbelianGroup.lift_apply_of,ContinuousMap.comp_apply]

def homology (f : C(X,Y)) : IntegralH1 X →+ IntegralH1 Y :=
  ((chains f).comp (endpointBoundary X).ker.subtype).codRestrict _ (by
    intro z
    change endpointBoundary Y (chains f z.val) = 0
    rw [← AddMonoidHom.comp_apply,chains_boundary,AddMonoidHom.comp_apply,
      show endpointBoundary X z.val = 0 from z.property,map_zero])

theorem chains_comp (g : C(Y,Z)) (f : C(X,Y)) :
    chains (g.comp f) = (chains g).comp (chains f) := by
  apply pathQuotient_ext
  intro p
  rw [AddMonoidHom.comp_apply,chains_apply,chains_apply,chains_apply]
  rfl

theorem homology_comp (g : C(Y,Z)) (f : C(X,Y)) (z : IntegralH1 X) :
    homology (g.comp f) z = homology g (homology f z) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (chains_comp g f) z.val

theorem homology_id (z : IntegralH1 X) : homology (ContinuousMap.id X) z = z := by
  have h : chains (ContinuousMap.id X) = AddMonoidHom.id _ := by
    apply pathQuotient_ext
    intro p
    rw [chains_apply]
    rfl
  exact Subtype.ext (DFunLike.congr_fun h z.val)

theorem homotopy (f g : C(X,Y)) (H : C(I × X,Y))
    (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x) :
    homology f = homology g := by
  let u (x : X) : C(I,Y) := ⟨fun t => H (t,x),by fun_prop⟩
  have hh (p : C(I,X)) : chains f (pathClass p) =
      chains g (pathClass p) - pathClass (u (p 1)) + pathClass (u (p 0)) := by
    have hs := square_relation (⟨fun q => H (q.2,p q.1),by fun_prop⟩ : C(I × I,Y))
      (f.comp p) (u (p 1)) (u (p 0)) (g.comp p)
      (fun t => h0 _) (fun _ => rfl) (fun _ => rfl) (fun t => h1 _)
    rw [chains_apply,chains_apply]
    calc
      _ = pathClass (f.comp p) + pathClass (u (p 1)) - pathClass (u (p 1)) := by abel
      _ = _ := by rw [hs]; abel
  exact AddMonoidHom.ext fun z =>
    Subtype.ext (eq_on_integralH1 (chains f) (chains g) (fun x => pathClass (u x)) hh z)

def cm (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

def marked (e : X ≃ₜ Y) : IntegralH1 X ≃+ IntegralH1 Y where
  toFun := homology (cm e)
  invFun := homology (cm e.symm)
  map_add' := map_add _
  left_inv z := by
    rw [← homology_comp]
    have h : (cm e.symm).comp (cm e) = ContinuousMap.id X :=
      ContinuousMap.ext fun x => e.symm_apply_apply x
    rw [h,homology_id]
  right_inv z := by
    rw [← homology_comp]
    have h : (cm e).comp (cm e.symm) = ContinuousMap.id Y :=
      ContinuousMap.ext fun y => e.apply_symm_apply y
    rw [h,homology_id]

def pullTorus (e : X ≃ₜ Y) : Torus Y → Torus X :=
  Quotient.lift (fun v : Periods Y => reduce (v.comp (marked e).toAddMonoidHom))
    (by
      intro v w h
      obtain ⟨m,hm⟩ := h
      apply Quotient.sound
      exact ⟨m.comp (marked e).toAddMonoidHom,by rw [hm];rfl⟩)

theorem torus_pull (e : X ≃ₜ Y) (v : Torus Y) :
    torusCharacter (pullTorus e v) =
      (torusCharacter v).comp (marked e).toAddMonoidHom := by
  exact Quotient.inductionOn v fun _ => rfl

def pullLine (e : X ≃ₜ Y) : DeRham Y → DeRham X :=
  Quotient.lift (fun L : FramedLine Y => line (L.comp (chains (cm e))))
    (by
      intro L M h
      obtain ⟨u,hu⟩ := h
      apply Quotient.sound
      refine ⟨fun x => u (e x),fun p => ?_⟩
      simp only [AddMonoidHom.comp_apply,chains_apply]
      exact hu ((cm e).comp p))

theorem line_pull (e : X ≃ₜ Y) (L : DeRham Y) :
    monodromy (pullLine e L) = (monodromy L).comp (marked e).toAddMonoidHom := by
  exact Quotient.inductionOn L fun _ => rfl

theorem fiber_natural (a : Anchors X) (b : Mark X) (a' : Anchors Y) (b' : Mark Y)
    (e : X ≃ₜ Y) (v : Torus Y) :
    pullLine e (fiberIso a' b' v) = fiberIso a b (pullTorus e v) := by
  apply a.holonomyEquiv.injective
  change monodromy (pullLine e (fiberIso a' b' v)) = monodromy (fiberIso a b (pullTorus e v))
  rw [line_pull,fiber_formula,fiber_formula,torus_pull]

end

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
