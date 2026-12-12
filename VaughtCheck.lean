import Init

-- 本节原样取自 VaughtFO 正式归档。
theorem Verified.VaughtFO.tag (A B C : Type) (F : A → A) (G : B → B) (H : C → C) (p : A → B) (q : A → C) (u z : A) : p (F u) = G (p u) → q (F (F u)) = H (q (F u)) → H (q z) = q z → (H (q (F u)) = H (q z) → q (F u) = q z) → (p (F u) = p z → q (F u) = q z → F u = z) → G (p u) = p z → F (F u) = z → F u = z := by
  intro left right fixed injective split deep second
  apply split
  exact _root_.Eq.trans left deep
  apply injective
  apply _root_.Eq.symm
  apply _root_.Eq.trans fixed
  apply _root_.Eq.trans
  apply _root_.Eq.symm
  exact _root_.congrArg q second
  exact right

theorem Verified.VaughtFO.avoid (t m bad : Nat) : 0 < m → bad ≤ t * m → bad < (t + 1) * m ∧ ¬ ((t + 1) * m ≤ bad) := by
  intro pos h
  constructor
  exact _root_.Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) pos)
  exact _root_.Nat.not_le_of_gt (Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) pos))

theorem Verified.VaughtFO.drop (X D I : Type) (q t : X → D) (C : X → Prop) (P : D → D → Prop) (rank : D → I) (lt : I → I → Prop) (u v : X) (b : D) : (C v → t v = b → lt (rank (q v)) (rank b)) → (P (q u) (q v) → ¬ lt (rank (q v)) (rank b)) → ¬ (C v ∧ t v = b ∧ P (q u) (q v)) := by
  intro lower least h
  exact least (And.right (And.right h)) (lower (And.left h) (And.left (And.right h)))

theorem Verified.VaughtFO.pivot (p d u v : Nat) : u ≤ p → (p = d → p < u) → (d < p → u = d) → (p < d → u = p) → (d < p → v = d) → (p < d → v = p) → u = v ∧ ¬ (d = p) := by
  intro hu he hu1 hu2 hv1 hv2
  constructor
  apply _root_.Or.elim (Nat.lt_trichotomy p d)
  intro h
  apply _root_.Eq.trans (hu2 h)
  exact _root_.Eq.symm (hv2 h)
  intro h
  apply _root_.Or.elim h
  intro e
  exact _root_.False.elim (Nat.not_lt_of_ge hu (he e))
  intro k
  apply _root_.Eq.trans (hu1 k)
  exact _root_.Eq.symm (hv1 k)
  intro h
  apply _root_.Nat.not_lt_of_ge hu
  apply he
  exact _root_.Eq.symm h

/-! 补充核验。以下代码在工作台归档以外，用同一版 Lean 直接检查。
    深度是逐点后继和可数交的表达式。列表头是最后加入的点。
    test 是给定语言中原子图相等的抽象接口。
    没有把具体模型构造、稳定性、序数树的存在或其有限匹配当作 Lean 已证。 -/
namespace VaughtCheck

inductive Depth where
  | zero
  | succ (b : Depth)
  | lim (f : Nat → Depth)

variable {M : Type}
abbrev Test (M : Type) := List M → List M → Prop

def BF (test : Test M) : Depth → List M → List M → Prop
  | .zero, a, b => test a b
  | .succ i, a, b =>
      (∀ x, ∃ y, BF test i (x :: a) (y :: b)) ∧
      (∀ y, ∃ x, BF test i (x :: a) (y :: b))
  | .lim f, a, b => ∀ n, BF test (f n) a b

-- 有限匹配系统给出回溯等价。两结构可各自重标到同一底集，test 可跨结构比较。
theorem fromSystem (test : Test M) (R : Depth → List M → List M → Prop)
    (atom : ∀ a b, R .zero a b → test a b)
    (move : ∀ i a b, R (.succ i) a b →
        (∀ x, ∃ y, R i (x :: a) (y :: b)) ∧ (∀ y, ∃ x, R i (x :: a) (y :: b)))
    (limit : ∀ f a b, R (.lim f) a b → ∀ n, R (f n) a b)
    (i : Depth) (a b : List M) (h : R i a b) : BF test i a b := by
  induction i generalizing a b with
  | zero => exact atom a b h
  | succ i ih =>
    constructor
    · intro x
      obtain ⟨y, m⟩ := (move i a b h).1 x
      exact ⟨y, ih _ _ m⟩
    · intro y
      obtain ⟨x, m⟩ := (move i a b h).2 y
      exact ⟨x, ih _ _ m⟩
  | lim f ih =>
    exact fun n => ih n a b (limit f a b h n)

-- 对任意未来的前缀也保持 test 的元组替换，在所有深度可用。
theorem substitute {test : Test M} {a b c d : List M}
    (valid : ∀ l r, test (l ++ a) (r ++ b) → test (l ++ c) (r ++ d))
    (i : Depth) (l r : List M) (h : BF test i (l ++ a) (r ++ b)) :
    BF test i (l ++ c) (r ++ d) := by
  induction i generalizing l r with
  | zero => exact valid l r h
  | succ i ih =>
    change (∀ x, ∃ y, BF test i (x :: (l ++ a)) (y :: (r ++ b))) ∧
           (∀ y, ∃ x, BF test i (x :: (l ++ a)) (y :: (r ++ b))) at h
    constructor
    · intro x
      obtain ⟨y, m⟩ := h.1 x
      exact ⟨y, ih (x :: l) (y :: r) m⟩
    · intro y
      obtain ⟨x, m⟩ := h.2 y
      exact ⟨x, ih (x :: l) (y :: r) m⟩
  | lim f ih => exact fun n => ih n l r (h n)

theorem toTest {test : Test M} (z : M)
    (forget : ∀ a b x y, test (x :: a) (y :: b) → test a b)
    (i : Depth) (a b : List M) (h : BF test i a b) : test a b := by
  induction i generalizing a b with
  | zero => exact h
  | succ i ih =>
    rw [BF] at h
    obtain ⟨y, m⟩ := h.1 z
    exact forget a b z y (ih _ _ m)
  | lim f ih => exact ih 0 a b (h 0)

structure Observations (M I : Type) where
  test : Test M
  q : M → M
  t : M → M
  K : I → M → Prop
  forget : ∀ a b x y, test (x :: a) (y :: b) → test a b
  project : ∀ x a y b l r, test (l ++ [x,a]) (r ++ [y,b]) →
    test (l ++ [q x]) (r ++ [q y])
  fiber : ∀ x a y b, test [x,a] [y,b] → t x = a → t y = b
  kernel : ∀ x a y b, test [x,a] [y,b] → ∀ i, K i x → K i y

variable {I : Type} (O : Observations M I)
def Common (x : M) := ∀ i, O.K i x

theorem transfer (i : Depth) (a b x : M)
    (h : BF O.test (.succ i) [a] [b]) (hc : Common O x) (ht : O.t x = a) :
    ∃ y, Common O y ∧ O.t y = b ∧ BF O.test i [O.q x] [O.q y] := by
  rw [BF] at h
  obtain ⟨y, m⟩ := h.1 x
  have base := toTest x O.forget i [x,a] [y,b] m
  exact ⟨y, fun j => O.kernel x a y b base j (hc j), O.fiber x a y b base ht,
    substitute (O.project x a y b) i [] [] m⟩

-- 只假定 test 的遗忘、取项和逐个核的读出，不假定无穷交本身一阶可定义。
-- “好点”表示在良基树那一个直和分量上的投影非零。
theorem noPlateau {J : Type} (rel : J → J → Prop) (wf : WellFounded rel)
    (rank : M → J) (good : M → Prop)
    (descend : ∀ b y, good b → Common O y → O.t y = b →
      good (O.q y) ∧ rel (rank (O.q y)) (rank b))
    (a u : Nat → M) (branch : ∀ n, Common O (u n) ∧
      O.t (u n) = a n ∧ O.q (u n) = a (n+1))
    (i : Depth) (b₀ : M) (hb : good b₀)
    (root : BF O.test i [a 0] [b₀]) :
    ¬ (∀ x y : M, BF O.test i [x] [y] → BF O.test (.succ i) [x] [y]) := by
  intro plateau
  have exclusion : ∀ j : J, ∀ b : M, rank b = j → good b →
      ∀ n : Nat, BF O.test i [a n] [b] → False := by
    intro j
    induction j using wf.induction with
    | h j ih =>
      intro b eq gb n pair
      obtain ⟨hc, ht, hq⟩ := branch n
      obtain ⟨v, hv, tv, mv⟩ := transfer O i (a n) b (u n) (plateau _ _ pair) hc ht
      let P := fun x y => good y ∧ BF O.test i [x] [y]
      have lower : Common O v → O.t v = b → rel (rank (O.q v)) (rank b) :=
        fun cv e => (descend b v gb cv e).2
      have minimal : P (O.q (u n)) (O.q v) → ¬ rel (rank (O.q v)) (rank b) := by
        intro p lt
        have m := p.2
        rw [hq] at m
        exact ih _ (eq ▸ lt) (O.q v) rfl p.1 (n+1) m
      exact Verified.VaughtFO.drop M M J O.q O.t (Common O) P rank rel
        (u n) v b lower minimal ⟨hv, tv, (descend b v gb hv tv).1, mv⟩
  exact exclusion _ b₀ rfl hb 0 root

-- 二元递减旗标的实质延拓步骤。每个无限二元串表示一个向量的坐标。
-- 此段不需要序列有有限支撑，也不要求一列相容陪集有极限点。
abbrev Bits := Nat → Bool
def Agree (x y : Bits) (n : Nat) := ∀ i, i < n → x i = y i

theorem otherBit (x y z : Bool) (hx : x ≠ z) (hy : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> first | rfl | contradiction

theorem agreeShorter {x y : Bits} {n m : Nat} (h : Agree x y n) (le : m ≤ n) :
    Agree x y m := fun i hi => h i (Nat.lt_of_lt_of_le hi le)

theorem centerTest {x y z : Bits} {m : Nat} (h : Agree x z m) :
    Agree x y m ↔ Agree z y m := by
  constructor
  · intro k i hi
    exact (h i hi).symm.trans (k i hi)
  · intro k i hi
    exact (h i hi).trans (k i hi)

-- 选择最接近旧点 k 的延拓。两侧在第 p 位都必须取与 k 相反的位。
theorem extendBits {U : Type} (f g : U → Bits) (x y : Bits) (p : Nat) (k : U)
    (old : ∀ u v n, Agree (f u) (f v) n ↔ Agree (g u) (g v) n)
    (near : Agree x (f k) p) (fresh : ∀ j, ¬ Agree x (f j) (p+1))
    (target : Agree y (g k) p) (changed : y p ≠ g k p) :
    ∀ j n, Agree x (f j) n ↔ Agree y (g j) n := by
  have through : ∀ j n, n ≤ p → (Agree x (f j) n ↔ Agree y (g j) n) := by
    intro j n le
    exact (centerTest (agreeShorter near le)).trans
      ((old k j n).trans (centerTest (agreeShorter target le)).symm)
  have xdiff : x p ≠ f k p := by
    intro e
    apply fresh k
    intro i hi
    exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (near i) (fun z => z.symm ▸ e)
  have tfresh : ∀ j, ¬ Agree y (g j) (p+1) := by
    intro j h
    have low := (through j p (Nat.le_refl _)).mpr (agreeShorter h (Nat.le_succ p))
    have fdiff : f j p ≠ f k p := by
      intro he
      have hk : Agree (f j) (f k) (p+1) := by
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | e
        · exact (low i l).symm.trans (near i l)
        · exact e.symm ▸ he
      have tg := (old j k (p+1)).mp hk
      exact changed ((h p (Nat.lt_succ_self p)).trans (tg p (Nat.lt_succ_self p)))
    apply fresh j
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | e
    · exact low i l
    · exact e.symm ▸ otherBit _ _ _ xdiff fdiff
  intro j n
  rcases Nat.lt_or_ge p n with lt | ge
  · exact ⟨fun h => False.elim (fresh j (agreeShorter h lt)),
           fun h => False.elim (tfresh j (agreeShorter h lt))⟩
  · exact through j n ge

-- 将有序支撑的局部条件转成整体下降。秩是非零良基投影的最小支撑标签。
theorem supportDescent {J N : Type} (rel : J → J → Prop)
    (sup : M → N → Prop) (label : N → J) (rank : M → J)
    (least : ∀ b, (∃ t, sup b t) → ∃ t, sup b t ∧ label t = rank b)
    (bounded : ∀ b t j, sup b t → rel (label t) j → rel (rank b) j)
    (child : ∀ v, Common O v → ∀ t, sup (O.t v) t →
      ∃ s, sup (O.q v) s ∧ rel (label s) (label t))
    (b v : M) (hb : ∃ t, sup b t) (hc : Common O v) (e : O.t v = b) :
    (∃ s, sup (O.q v) s) ∧ rel (rank (O.q v)) (rank b) := by
  obtain ⟨t, ht, eq⟩ := least b hb
  obtain ⟨s, hs, lt⟩ := child v hc t (e.symm ▸ ht)
  exact ⟨⟨s,hs⟩, bounded _ s _ hs (eq ▸ lt)⟩

-- F₂ 有限支撑按奇偶求和。输出位为 1 时，至少有一个输入项贡献 1。
def parity {N : Type} (contributes : N → Bool) : List N → Bool
  | [] => false
  | x :: xs => xor (contributes x) (parity contributes xs)

theorem oddGivesTerm {N : Type} (contributes : N → Bool) (xs : List N) :
    parity contributes xs = true → ∃ x, x ∈ xs ∧ contributes x = true := by
  induction xs with
  | nil => intro h; contradiction
  | cons a xs ih =>
    intro h
    cases e : contributes a with
    | true => exact ⟨a, List.Mem.head _, e⟩
    | false =>
      change xor (contributes a) (parity contributes xs) = true at h
      rw [e] at h
      have v : parity contributes xs = true := by
        cases k : parity contributes xs with
        | true => rfl
        | false => rw [k] at h; contradiction
      obtain ⟨x, hx, ev⟩ := ih v
      exact ⟨x, List.Mem.tail _ hx, ev⟩
-- 用支撑列表和逐个孩子的 F₂ 贡献直接实例化无稳定级的抽象结论。
theorem noPlateauOfSupport {J N : Type} (rel : J → J → Prop) (wf : WellFounded rel)
    (nodes : M → List N) (label : N → J) (rank : M → J)
    (least : ∀ b, (∃ t, t ∈ nodes b) → ∃ t, t ∈ nodes b ∧ label t = rank b)
    (bounded : ∀ b t j, t ∈ nodes b → rel (label t) j → rel (rank b) j)
    (sends : N → N → Bool)
    (down : ∀ t s, sends t s = true → rel (label s) (label t))
    (image : ∀ v, Common O v → ∀ t, t ∈ nodes (O.t v) →
      parity (sends t) (nodes (O.q v)) = true)
    (a u : Nat → M) (branch : ∀ n, Common O (u n) ∧
      O.t (u n) = a n ∧ O.q (u n) = a (n+1))
    (i : Depth) (b₀ : M) (hb : ∃ t, t ∈ nodes b₀)
    (root : BF O.test i [a 0] [b₀]) :
    ¬ (∀ x y : M, BF O.test i [x] [y] → BF O.test (.succ i) [x] [y]) := by
  let sup : M → N → Prop := fun b t => t ∈ nodes b
  have child : ∀ v, Common O v → ∀ t, sup (O.t v) t →
      ∃ s, sup (O.q v) s ∧ rel (label s) (label t) := by
    intro v h t ht
    obtain ⟨s, hs, e⟩ := oddGivesTerm (sends t) _ (image v h t ht)
    exact ⟨s, hs, down t s e⟩
  exact noPlateau O rel wf rank (fun b => ∃ t, sup b t)
    (supportDescent O rel sup label rank least bounded child) a u branch i b₀ hb root

-- 有限陪集族。K n b 表示第 b 格通过前 n 项，goal 表示通过全部项。
-- 由各格的局部层上界得到一个共同层。仅需有限归纳，无须可数选择。
theorem finiteCut {B : Type} (K : Nat → B → Prop) (goal : B → Prop)
    (decreasing : ∀ n m b, n ≤ m → K m b → K n b)
    (localCut : ∀ b, ∃ n, K n b → goal b)
    (cells : List B) : ∃ m, ∀ b, b ∈ cells → K m b → goal b := by
  induction cells with
  | nil =>
    exact ⟨0, fun _ e => nomatch e⟩
  | cons c tail ih =>
    obtain ⟨n, h⟩ := localCut c
    obtain ⟨m, t⟩ := ih
    refine ⟨n+m, ?_⟩
    intro b hb test
    cases hb with
    | head => exact h (decreasing n (n+m) c (Nat.le_add_right _ _) test)
    | tail _ hmem => exact t b hmem (decreasing m (n+m) b (Nat.le_add_left _ _) test)

-- 有限计数。choices 是选择的列表，允许重复的和；每项按选择算一次。
def hits {B : Type} (p : B → Bool) : List B → Nat
  | [] => 0
  | b :: bs => (if p b then 1 else 0) + hits p bs

theorem hitsOr {B : Type} (p q : B → Bool) (xs : List B) :
    hits (fun b => p b || q b) xs ≤ hits p xs + hits q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have one : (if p b || q b then 1 else 0 : Nat) ≤
        (if p b then 1 else 0) + (if q b then 1 else 0) := by
      cases p b <;> cases q b <;> first | exact Nat.le_refl _ | exact Nat.le_succ _
    change _ + hits (fun b => p b || q b) bs ≤
      ((if p b then 1 else 0) + hits p bs) + ((if q b then 1 else 0) + hits q bs)
    rw [Nat.add_add_add_comm]
    exact Nat.add_le_add one ih

def anyBad {B : Type} : List (B → Bool) → B → Bool
  | [], _ => false
  | p :: ps, b => p b || anyBad ps b

theorem unionBound {B : Type} (xs : List B) (m : Nat) (ps : List (B → Bool))
    (cover : ∀ p, p ∈ ps → hits p xs ≤ m) :
    hits (anyBad ps) xs ≤ ps.length * m := by
  induction ps with
  | nil =>
    have z : hits (anyBad ([] : List (B → Bool))) xs = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        change 0 + hits (anyBad ([] : List (B → Bool))) xs = 0
        exact (Nat.zero_add _).trans (ih (fun _ hp => nomatch hp))
    rw [z]
    exact Nat.zero_le _
  | cons p ps ih =>
    have step := hitsOr p (anyBad ps) xs
    have old := ih (fun q h => cover q (List.Mem.tail _ h))
    have total := Nat.add_le_add (cover p (List.Mem.head _)) old
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (List.length ps * m) m]
    exact Nat.le_trans step total

theorem cannotCover {B : Type} (xs : List B) (m : Nat) (ps : List (B → Bool))
    (pos : 0 < m) (sz : xs.length = (ps.length+1)*m)
    (cover : ∀ p, p ∈ ps → hits p xs ≤ m) :
    ¬ (∀ x, x ∈ xs → anyBad ps x = true) := by
  have bound := Verified.VaughtFO.avoid _ _ _ pos (unionBound xs m ps cover)
  intro all
  have full : ∀ l : List B, (∀ x, x ∈ l → anyBad ps x = true) →
      hits (anyBad ps) l = l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h
      rw [hits, h x (List.Mem.head _), ih (fun y k => h y (List.Mem.tail _ k))]
      exact Nat.add_comm 1 l.length
  exact bound.2 (Nat.le_of_eq (sz.symm.trans (full xs all).symm))


-- 从有限回合的可见性推导 ω 加任意递归深度的传递。
def finite : Nat → Depth
 | 0 => .zero
 | n+1 => .succ (finite n)

def omega : Depth := .lim finite

-- d 表示 ξ 的逐步构造，after d 表示 ω+ξ。
def after : Depth → Depth
 | .zero => omega
 | .succ d => .succ (after d)
 | .lim ds => .lim (fun n => after (ds n))

def Erases (test : Test M) : Prop :=
  ∀ l r x y a b, test (l ++ (x :: a)) (r ++ (y :: b)) → test (l ++ a) (r ++ b)

theorem trimMove {test : Test M} (er : Erases test) (pt : M) (d : Depth)
    (a b : List M) (h : BF test (.succ d) a b) : BF test d a b := by
  rw [BF] at h
  obtain ⟨y, edit⟩ := h.1 pt
  exact substitute (fun l r => er l r pt y a b) d [] [] edit

theorem floorOmega {test : Test M} (er : Erases test) (pt : M)
    (d : Depth) (a b : List M) (h : BF test (after d) a b) : BF test omega a b := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih (trimMove er pt (after d) _ _ h)
  | lim ds ih => exact ih 0 (h 0)

-- 迭代像层。F n u x 包含域约束，并表示 L^n u = x。
abbrev Powers (M : Type) := Nat → M → M → Prop
def Deep (F : Powers M) : Depth → M → Prop
 | .zero, x => ∀ n, ∃ u, F n u x
 | .succ d, x => ∀ n, ∃ u, Deep F d u ∧ F n u x
 | .lim ds, x => ∀ n, Deep F (ds n) x

-- 每个固定长度的幂关系能用某个有限回合数传递，长度没有统一上界。
def Visible (test : Test M) (F G : Powers M) : Prop :=
  ∀ n, ∃ k, ∀ u x v y, BF test (finite k) [u,x] [v,y] → F n u x → G n v y

-- 只用列表递归的结合律证明，不引入额外公理。
theorem appendAssoc (l r s : List M) : (l ++ r) ++ s = l ++ (r ++ s) := by
  induction l with
  | nil => rfl
  | cons h t ih => exact congrArg (List.cons h) ih

theorem deepTransfer {test : Test M} (er : Erases test) {F G : Powers M}
    (visible : Visible test F G)
    (d : Depth) (x y : M) (h : BF test (after d) [x] [y]) (hx : Deep F d x) :
    Deep G d y := by
  induction d generalizing x y with
  | zero =>
    intro n
    obtain ⟨u, fact⟩ := hx n
    obtain ⟨k, testK⟩ := visible n
    have play : BF test (.succ (finite k)) [x] [y] := h (k+1)
    rw [BF] at play
    obtain ⟨v, step⟩ := play.1 u
    exact ⟨v, testK _ _ _ _ step fact⟩
  | succ d ih =>
    intro n
    obtain ⟨u, du, fact⟩ := hx n
    obtain ⟨k, testK⟩ := visible n
    change BF test (.succ (after d)) [x] [y] at h
    rw [BF] at h
    obtain ⟨v, step⟩ := h.1 u
    have powers := floorOmega er u d _ _ step
    have del : ∀ l r, test (l ++ [u,x]) (r ++ [v,y]) →
        test (l ++ [u]) (r ++ [v]) := by
      intro l r
      have z := er (l ++ [u]) (r ++ [v]) x y [] []
      rw [appendAssoc, appendAssoc, appendAssoc, appendAssoc] at z
      exact z
    have justUV := substitute del (after d) [] [] step
    exact ⟨v, ih u v justUV du, testK _ _ _ _ (powers k) fact⟩
  | lim ds ih =>
    intro n
    exact ih n x y (h n) (hx n)

-- 一个带标记的正见证与另一模型的全称排除给出空元组的后继分离。
theorem separateNext {test : Test M} (er : Erases test) {F G : Powers M}
    (visible : Visible test F G) (d : Depth)
    (signal other : M → Prop)
    (read : ∀ x y, BF test omega [x] [y] → signal x → other y)
    (one : ∃ x, Deep F d x ∧ signal x)
    (none : ∀ y, Deep G d y → ¬ other y) :
    ¬ BF test (.succ (after d)) [] [] := by
  intro h
  rw [BF] at h
  obtain ⟨x, dx, sx⟩ := one
  obtain ⟨y, step⟩ := h.1 x
  exact none y (deepTransfer er visible d x y step dx) (read x y (floorOmega er x d _ _ step) sx)

-- 对偶的下界。0 级树位置本身必须已经支持每个有限回合数。
theorem afterSystem (test : Test M) (R : Depth → List M → List M → Prop)
    (base : ∀ a b, R .zero a b → ∀ n, BF test (finite n) a b)
    (move : ∀ i a b, R (.succ i) a b →
        (∀ x, ∃ y, R i (x :: a) (y :: b)) ∧ (∀ y, ∃ x, R i (x :: a) (y :: b)))
    (limit : ∀ f a b, R (.lim f) a b → ∀ n, R (f n) a b)
    (i : Depth) (a b : List M) (h : R i a b) : BF test (after i) a b := by
  induction i generalizing a b with
  | zero => exact base a b h
  | succ i ih =>
    constructor
    · intro x
      obtain ⟨y, m⟩ := (move i a b h).1 x
      exact ⟨y, ih _ _ m⟩
    · intro y
      obtain ⟨x, m⟩ := (move i a b h).2 y
      exact ⟨x, ih _ _ m⟩
  | lim f ih => exact fun n => ih n a b (limit f a b h n)

-- 在同一标记的目标分量上算子归零，余下的稳定像上单射。
theorem noFakeTag {B C : Type} (G : Powers M) (d : Depth)
    (L : M → M) (K : B → B) (H : C → C) (p : M → B) (q : M → C) (z : M)
    (left : ∀ y, p (L y) = K (p y)) (right : ∀ y, q (L y) = H (q y))
    (fixed : H (q z) = q z)
    (inj : ∀ y, Deep G d y → H (q (L y)) = H (q z) → q (L y) = q z)
    (split : ∀ a, p a = p z → q a = q z → a = z)
    (kill : ∀ y, Deep G d y → K (p y) = p z) :
    ∀ y, Deep G d y → ¬ (L (L y) = z ∧ L y ≠ z) := by
  intro y dy witness
  exact witness.2 (Verified.VaughtFO.tag M B C L K H p q y z
    (left y) (right (L y)) fixed (inj y dy) (split (L y)) (kill y dy) witness.1)

-- 良基指标下的等价重写。P i 与 Q i 可用所有严格前级的要求刻画。
theorem blocks (I A B : Type) (lt : I → I → Prop) (wf : WellFounded lt) (E : I → A → B → Prop) (P : I → A → Prop) (Q : I → B → Prop) (K : B → Prop) (F : Nat → A → A → Prop) (G : Nat → B → B → Prop) :
    (∀ i x y, E i x y → P i x → K y) →
    (∀ i x, P i x → ∀ j, lt j i → ∀ n, ∃ u, P j u ∧ F n u x) →
    (∀ i y, K y → (∀ j, lt j i → ∀ n, ∃ v, Q j v ∧ G n v y) → Q i y) →
    (∀ i j, lt j i → ∀ x y, E i x y → ∀ u, ∃ v, E j u v ∧ ∀ n, F n u x → G n v y) →
    ∀ i x y, E i x y → P i x → Q i y := by
  intro base left right move i
  induction i using wf.induction with
  | h i ih =>
    intro x y m hx
    apply right i y (base i x y m hx)
    intro j small n
    obtain ⟨u, hu, eq⟩ := left i x hx j small n
    obtain ⟨v, hv, trans⟩ := move i j small x y m u
    exact ⟨v, ih j small u v hv hu, trans n eq⟩

-- 沿共同子模合并。X 中 x 的商像为 π x，small 对应基底。
-- 外部给出两个同态的核各自等于可提升集，以下证明两核的等价判据。
structure LiftTest (X Q : Type) where
  Z : X → Prop
  Y : X → Prop
  small : X → Prop
  proj : X → Q
  first : Q → Prop
  second : Q → Prop
  dif : X → X → X
  same : ∀ x y, proj x = proj y → small (dif x y)
  sub : ∀ x y, Z x → Z y → Z (dif x y)
  add : ∀ x y, Y (dif x y) → Y y → Y x
  exactFirst : ∀ v, first v ↔ ∃ x, Z x ∧ proj x = v
  exactSecond : ∀ v, second v ↔ ∃ y, Z y ∧ Y y ∧ proj y = v

theorem kernelCriterion {X Q : Type} (E : LiftTest X Q) :
    (∀ x, E.Z x → E.Y x) ↔
    (∀ x, E.small x → E.Z x → E.Y x) ∧ (∀ v, E.first v ↔ E.second v) := by
  constructor
  · intro inside
    constructor
    · exact fun x _ => inside x
    · intro v
      constructor
      · intro h
        obtain ⟨x,hx,eq⟩ := (E.exactFirst v).mp h
        exact (E.exactSecond v).mpr ⟨x,hx,inside x hx,eq⟩
      · intro h
        obtain ⟨y,hy,_,eq⟩ := (E.exactSecond v).mp h
        exact (E.exactFirst v).mpr ⟨y,hy,eq⟩
  · intro pair x hx
    have first := (E.exactFirst (E.proj x)).mpr ⟨x,hx,rfl⟩
    obtain ⟨y,hy,yy,eq⟩ := (E.exactSecond (E.proj x)).mp ((pair.2 _).mp first)
    exact E.add x y (pair.1 _ (E.same _ _ eq.symm) (E.sub x y hx hy)) yy

-- 递减链代表的陪集在逆极限商中为零，恰好可由同一代表同时修正。
-- relation n u a 表示 u-a 在第 n 层。相容性与逐层提升由具体模提供。
theorem coherentCorrection {X A : Type}
    (rel : Nat → X → A → Prop) (same : Nat → A → A → Prop)
    (u : X) (s : Nat → A)
    (rep : ∀ n, rel n u (s n))
    (uniq : ∀ n a b, rel n u a → rel n u b → same n a b)
    (change : ∀ n a b, rel n u a → same n a b → rel n u b) :
    (∃ a, ∀ n, rel n u a) ↔ (∃ a, ∀ n, same n (s n) a) := by
  constructor
  · intro lifted
    obtain ⟨a, ha⟩ := lifted
    exact ⟨a, fun n => uniq n (s n) a (rep n) (ha n)⟩
  · intro flat
    obtain ⟨a, ha⟩ := flat
    exact ⟨a, fun n => change n (s n) a (rep n) (ha n)⟩

-- 有限支撑按不同的来源列出。删除任意零项不改总和。
def foldGroup {H : Type} (plus : H → H → H) (z : H) : List H → H
  | [] => z
  | a::l => plus a (foldGroup plus z l)

def nonzeroCount {H : Type} (z : H) (testZ : ∀ x, Decidable (x = z)) : List H → Nat
  | [] => 0
  | a::l => @ite Nat (a = z) (testZ a) (nonzeroCount z testZ l)
      (Nat.succ (nonzeroCount z testZ l))

theorem zeroCount {H : Type} (plus : H → H → H) (z : H)
    (lzero : ∀ a, plus z a = a) (testZ : ∀ x, Decidable (x = z)) (l : List H)
    (h : nonzeroCount z testZ l = 0) :
    foldGroup plus z l = z ∧ ∀ a, a ∈ l → a = z := by
  induction l with
  | nil => exact ⟨rfl, fun _ h => nomatch h⟩
  | cons a l ih =>
    change (@ite Nat (a = z) (testZ a) (nonzeroCount z testZ l) (Nat.succ (nonzeroCount z testZ l))) = _ at h
    generalize hd : testZ a = decision at h
    cases decision with
    | isTrue eq =>
      obtain ⟨sum, all⟩ := ih h
      constructor
      · rw [foldGroup, eq, lzero, sum]
      · intro b hb
        cases hb with
        | head => exact eq
        | tail _ hb => exact all _ hb
    | isFalse ne =>
      exact False.elim (Nat.noConfusion (show Nat.succ (nonzeroCount z testZ l) = 0 from h))

theorem oneCannotCancel {H : Type} (plus : H → H → H) (z : H)
    (lzero : ∀ a, plus z a = a) (rzero : ∀ a, plus a z = a)
    (testZ : ∀ x, Decidable (x = z)) (l : List H)
    (h : nonzeroCount z testZ l = 1) : foldGroup plus z l ≠ z := by
  induction l with
  | nil => exact False.elim (Nat.noConfusion h)
  | cons a l ih =>
    change (@ite Nat (a = z) (testZ a) (nonzeroCount z testZ l) (Nat.succ (nonzeroCount z testZ l))) = _ at h
    generalize hd : testZ a = decision at h
    cases decision with
    | isTrue eq =>
      rw [foldGroup,eq,lzero]
      exact ih h
    | isFalse ne =>
      have sum := (zeroCount plus z lzero testZ l (Nat.succ.inj h)).1
      rw [foldGroup, sum, rzero]
      exact ne

theorem twoNeeded {H : Type} (plus : H → H → H) (z : H)
    (lzero : ∀ a, plus z a = a) (rzero : ∀ a, plus a z = a)
    (testZ : ∀ x, Decidable (x = z)) (l : List H)
    (cancel : foldGroup plus z l = z) (failure : ¬ (∀ a, a ∈ l → a = z)) :
    2 ≤ nonzeroCount z testZ l := by
  cases how : nonzeroCount z testZ l with
  | zero => exact False.elim (failure (zeroCount plus z lzero testZ l how).2)
  | succ n =>
    cases n with
    | zero => exact False.elim (oneCannotCancel plus z lzero rzero testZ l how cancel)
    | succ k => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))

-- 任一输入位可精确地从输出模型读出，就排除不同分支上的同构。
theorem differentModels {S : Type} (build : (Nat → Bool) → S)
    (iso : S → S → Prop) (hit : S → Nat → Prop)
    (constant : ∀ A B, iso A B → ∀ k, hit A k ↔ hit B k)
    (readBit : ∀ s k, hit (build s) k ↔ s k = true)
    (s t : Nat → Bool) (k : Nat) (diff : s k ≠ t k) :
    ¬ iso (build s) (build t) := by
  intro h
  have eq := ((readBit s k).symm.trans (constant _ _ h k)).trans (readBit t k)
  cases hs : s k with
  | false =>
    cases ht : t k with
    | false => exact diff (hs.trans ht.symm)
    | true => exact Bool.noConfusion (hs.symm.trans (eq.mpr ht))
  | true => exact diff (hs.trans (eq.mp hs).symm)

end VaughtCheck
#print axioms Verified.VaughtFO.pivot
#print axioms Verified.VaughtFO.drop
#print axioms VaughtCheck.fromSystem
#print axioms VaughtCheck.substitute
#print axioms VaughtCheck.toTest
#print axioms VaughtCheck.transfer
#print axioms VaughtCheck.noPlateau

#print axioms VaughtCheck.otherBit
#print axioms VaughtCheck.agreeShorter
#print axioms VaughtCheck.centerTest
#print axioms VaughtCheck.extendBits
#print axioms VaughtCheck.supportDescent
#print axioms VaughtCheck.oddGivesTerm
#print axioms Verified.VaughtFO.avoid
#print axioms VaughtCheck.noPlateauOfSupport
#print axioms VaughtCheck.finiteCut
#print axioms VaughtCheck.hitsOr
#print axioms VaughtCheck.unionBound
#print axioms VaughtCheck.cannotCover
#print axioms Verified.VaughtFO.tag
#print axioms VaughtCheck.trimMove
#print axioms VaughtCheck.floorOmega
#print axioms VaughtCheck.appendAssoc
#print axioms VaughtCheck.deepTransfer
#print axioms VaughtCheck.separateNext
#print axioms VaughtCheck.afterSystem
#print axioms VaughtCheck.noFakeTag
#print axioms VaughtCheck.blocks
#print axioms VaughtCheck.kernelCriterion
#print axioms VaughtCheck.coherentCorrection
#print axioms VaughtCheck.zeroCount
#print axioms VaughtCheck.oneCannotCancel
#print axioms VaughtCheck.twoNeeded
#print axioms VaughtCheck.differentModels

-- 两条后续工作台证明沿用归档原文。
theorem Verified.VaughtFO.cutoff (D : Type) (H : D → Prop) (h : D → Nat) (x y : D) (n j : Nat) (hit : Nat → Prop) : (H x → H y → x ≠ y → hit j) → H x → ¬ hit j → (hit n → hit j ∨ (H y ∧ n ≤ h y)) → hit n → n ≤ h x := by
  intro cross hx missing read yes
  apply _root_.Or.elim (read yes)
  intro hj
  exact _root_.False.elim (missing hj)
  intro wit
  apply _root_.Nat.le_of_not_gt
  intro bad
  apply missing
  apply cross hx wit.left
  intro eq
  apply _root_.Nat.not_le_of_gt bad
  apply _root_.Nat.le_trans wit.right
  apply _root_.Nat.le_of_eq
  apply _root_.congrArg h
  exact _root_.Eq.symm eq

theorem Verified.VaughtFO.shear (X Q P : Type) (p : X → Q) (t : X → P) (g r : X → X) (a b : X) : (t (g a) = t a → p (g a) = p a) → t (g a) = t a → p (r (g a)) = p (g a) → r (g a) = b → p b = p a := by
  intro detect fix proj cut
  apply _root_.Eq.trans
  apply _root_.congrArg p
  exact _root_.Eq.symm cut
  exact _root_.Eq.trans proj (detect fix)

namespace VaughtCheck

/- 单项差属于指定子群时，有限次替换仍保留该陪集。这里只使用加法同余。 -/
theorem replace (D : Type) (add : D → D → D) (R : D → D → Prop) (L : D → Prop) (x y X Y : Nat → D) (n : Nat) : (∀ a b c d, R a b → R c d → R (add a c) (add b d)) → (∀ a b, R a b → L b → L a) → R (X 0) (Y 0) → (∀ i, X (i+1) = add (x i) (X i)) → (∀ i, Y (i+1) = add (y i) (Y i)) → (∀ i, R (x i) (y i)) → L (Y n) → L (X n) := by
  intro compat closed start left right point last
  apply closed (X n) (Y n) _ last
  apply _root_.Nat.rec (motive := fun i => R (X i) (Y i)) start
  intro i ih
  rw [left i, right i]
  exact compat (x i) (y i) (X i) (Y i) (point i) ih

/- 有限轨道可用同一个有限探测层 t 区分。各级的投影 r、变换 g 可以不同，
   同时代表 b 在所有量词之前选定。 -/
theorem commonRepresentative {X P : Type} (Q : Nat → Type)
    (p : ∀ n, X → Q n) (t : X → P) (a b : X)
    (data : ∀ n, ∃ g r : X → X,
        (t (g a) = t a → p n (g a) = p n a) ∧ t (g a) = t a ∧
        p n (r (g a)) = p n (g a) ∧ r (g a) = b) :
    ∀ n, p n b = p n a := by
  intro n
  obtain ⟨g,r,det,fix,pr,cut⟩ := data n
  exact Verified.VaughtFO.shear X (Q n) P (p n) t g r a b det fix pr cut

/- 若所有层在 P 内的核从 m 起不变，一条有限商等式就保证整列相同。
   same n x y 代表 x,y 在第 n 个商中的像相同。 -/
theorem finiteTest {X : Type} (P : X → Prop) (same : Nat → X → X → Prop) (m : Nat)
    (down : ∀ n k, n ≤ k → ∀ x y, same k x y → same n x y)
    (stable : ∀ k, m ≤ k → ∀ x y, P x → P y → same m x y → same k x y)
    (x y : X) (hx : P x) (hy : P y) (eq : same m x y) : ∀ n, same n x y := by
  intro n
  cases Nat.le_total n m with
  | inl h => exact down n m h x y eq
  | inr h => exact stable n h x y hx hy eq

/- 补充检验中的“存在正位而有缺位，则所有通过位一致有界”。 -/
theorem bound (D : Type) (H : D → Prop) (deep : D → Nat → Prop) (hit : Nat → Prop) (p j : Nat) : (∀ x, (∀ n, deep x n) ∨ ∃ m, ∀ n, m < n → ¬ deep x n) → (∀ x, H x → (∀ n, deep x n) → ∀ n, hit n) → (∀ x y, H x → H y → x ≠ y → ∀ n, hit n) → (∀ n, hit n → (∀ k, hit k) ∨ ∃ x, H x ∧ deep x n) → hit p → ¬ hit j → ∃ m, ∀ n, m < n → ¬ hit n := by
  intro depth infinity collision read yes no
  apply _root_.Or.elim (read p yes)
  intro all
  exact _root_.False.elim (no (all j))
  intro found
  apply _root_.Exists.elim found
  intro x hx
  apply _root_.Or.elim (depth x)
  intro full
  exact _root_.False.elim (no (infinity x hx.left full j))
  intro cut
  apply _root_.Exists.elim cut
  intro m hm
  apply _root_.Exists.intro m
  intro n high present
  apply _root_.Or.elim (read n present)
  intro all
  exact no (all j)
  intro other
  apply _root_.Exists.elim other
  intro y hy
  apply no
  apply collision x y hx.left hy.left
  intro eq
  apply hm n high
  exact _root_.Eq.mpr (_root_.congrArg (fun a => deep a n) eq) hy.right

namespace Mask

variable {D X : Type}

-- J t i 表示存在 z ∈ C' 使 q(z)=h_i(t)。J false i 由零向量实现。
def hit (C : X → Prop) (s : X → Bool) (d : X → D) (o : D)
    (L : D → Nat → Prop) (J : Bool → Nat → Prop) (i : Nat) : Prop :=
  ∃ a b x, C a ∧ C b ∧ C x ∧ s a = false ∧ (∀ n, L (d b) n) ∧ L (d x) i ∧
    J (s x) i ∧ (d a ≠ o ∨ s b = true ∨ s x = true)

def graph (C : X → Prop) (s : X → Bool) (d : X → D) (t : Bool) (v : D) : Prop :=
  ∃ x, C x ∧ s x = t ∧ d x = v

def gate (H : Bool → D → Prop) (o : D)
    (L : D → Nat → Prop) (J : Bool → Nat → Prop) (i : Nat) : Prop :=
  (∃ v, H false v ∧ v ≠ o) ∨
  (∃ v, H true v ∧ ∀ n, L v n) ∨
  (∃ v, H true v ∧ L v i ∧ J true i)

theorem hitIffGate (C : X → Prop) (s : X → Bool) (d : X → D) (o : D)
    (L : D → Nat → Prop) (J : Bool → Nat → Prop) (z : X)
    (cz : C z) (sz : s z = false) (dz : d z = o)
    (lo : ∀ n, L o n) (jo : ∀ n, J false n) (i : Nat) :
    hit C s d o L J i ↔ gate (graph C s d) o L J i := by
  have lz : ∀ n, L (d z) n := by rw [dz]; exact lo
  have jz : J (s z) i := by rw [sz]; exact jo i
  constructor
  · rintro ⟨a,b,x,ca,cb,cx,sa,lb,lx,jx,h⟩
    rcases h with ha | hb | hx
    · exact Or.inl ⟨d a,⟨a,ca,sa,rfl⟩,ha⟩
    · exact Or.inr (Or.inl ⟨d b,⟨b,cb,hb,rfl⟩,lb⟩)
    · rw [hx] at jx
      exact Or.inr (Or.inr ⟨d x,⟨x,cx,hx,rfl⟩,lx,jx⟩)
  · intro h
    rcases h with ⟨v,⟨a,ca,sa,da⟩,ne⟩ | ⟨v,⟨b,cb,sb,db⟩,lb⟩ | ⟨v,⟨x,cx,sx,dx⟩,lx,jx⟩
    · exact ⟨a,z,z,ca,cz,cz,sa,lz,lz i,jz,Or.inl (fun h => ne (da.symm.trans h))⟩
    · rw [← db] at lb
      exact ⟨z,b,z,cz,cb,cz,sz,lb,lz i,jz,Or.inr (Or.inl sb)⟩
    · rw [← dx] at lx
      rw [← sx] at jx
      exact ⟨z,z,x,cz,cz,cx,sz,lz,lx,jx,Or.inr (Or.inr sx)⟩

theorem bounded (H : Bool → D → Prop) (o : D)
    (L : D → Nat → Prop) (J : Bool → Nat → Prop)
    (depth : ∀ x, (∀ n, L x n) ∨ ∃ m, ∀ n, m < n → ¬ L x n)
    (add : ∀ x y, H true x → H true y → x ≠ y → ∃ v, H false v ∧ v ≠ o)
    (p j : Nat) (yes : gate H o L J p) (no : ¬ gate H o L J j) :
    ∃ m, ∀ n, m < n → ¬ gate H o L J n := by
  apply bound D (H true) L (gate H o L J) p j depth _ _ _ yes no
  · exact fun x hx h _ => Or.inr (Or.inl ⟨x,hx,h⟩)
  · exact fun x y hx hy ne _ => Or.inl (add x y hx hy ne)
  · intro i h
    rcases h with a | b | ⟨x,hx,h,_⟩
    · exact Or.inl (fun _ => Or.inl a)
    · exact Or.inl (fun _ => Or.inr (Or.inl b))
    · exact Or.inr ⟨x,hx,h⟩

-- 深度模型以 0 代表无限深度的零元，m+1 代表深度恰为 m 的非零标签。
def line (m : Nat) (t : Bool) (x : Nat) : Prop :=
  x = (if t then m+1 else 0)
def flag (x i : Nat) : Prop := x = 0 ∨ i < x
def choose (F : Nat → Prop) (t : Bool) (i : Nat) : Prop := t = false ∨ F i

theorem realizeBounded (m : Nat) (F : Nat → Prop) (h : ∀ i, F i → i ≤ m) (i : Nat) :
    gate (line m) 0 flag (choose F) i ↔ F i := by
  constructor
  · intro g
    rcases g with ⟨v,hv,ne⟩ | ⟨v,hv,all⟩ | ⟨_,_,_,e | f⟩
    · exact False.elim (ne hv)
    · change v = m+1 at hv
      cases all v with
      | inl eq => exact False.elim (Nat.noConfusion (hv.symm.trans eq))
      | inr lt => exact False.elim (Nat.lt_irrefl v lt)
    · exact False.elim (Bool.noConfusion e)
    · exact f
  · intro fi
    exact Or.inr (Or.inr ⟨m+1,rfl,Or.inr (Nat.lt_succ_of_le (h i fi)),Or.inr fi⟩)

theorem realizeAll (J : Bool → Nat → Prop) (i : Nat) :
    gate (fun _ x => x = 0) 0 flag J i :=
  Or.inr (Or.inl ⟨0,rfl,fun _ => Or.inl rfl⟩)

theorem noUnboundedProper (H : Bool → D → Prop) (o : D)
    (L : D → Nat → Prop) (J : Bool → Nat → Prop)
    (depth : ∀ x, (∀ n, L x n) ∨ ∃ m, ∀ n, m < n → ¬ L x n)
    (add : ∀ x y, H true x → H true y → x ≠ y → ∃ v, H false v ∧ v ≠ o)
    (j : Nat) (no : ¬ gate H o L J j)
    (unbounded : ∀ m, ∃ i, m < i ∧ gate H o L J i) : False := by
  obtain ⟨p,_,yes⟩ := unbounded 0
  obtain ⟨m,hm⟩ := bounded H o L J depth add p j yes no
  obtain ⟨i,hi,h⟩ := unbounded m
  exact hm i hi h


-- 带投影的公共核相加，把两种非零标量标签送到零标量上的非零标签。
theorem collision {C : X → Prop} {s : X → Bool} {d : X → D} {o : D}
    (plus : X → X → X) (cc : ∀ x y, C x → C y → C (plus x y))
    (ss : ∀ x y, s x = true → s y = true → s (plus x y) = false)
    (dd : ∀ x y, d (plus x y) = o → d x = d y) :
    ∀ u v, graph C s d true u → graph C s d true v → u ≠ v →
      ∃ w, graph C s d false w ∧ w ≠ o := by
  rintro u v ⟨x,cx,sx,dx⟩ ⟨y,cy,sy,dy⟩ ne
  refine ⟨d (plus x y),⟨plus x y,cc x y cx cy,ss x y sx sy,rfl⟩,?_⟩
  intro eq
  exact ne (dx.symm.trans ((dd x y eq).trans dy))

theorem boundForOriginalTest (C : X → Prop) (s : X → Bool) (d : X → D) (o : D)
    (L : D → Nat → Prop) (J : Bool → Nat → Prop) (z : X)
    (cz : C z) (sz : s z = false) (dz : d z = o)
    (lo : ∀ n, L o n) (jo : ∀ n, J false n)
    (depth : ∀ x, (∀ n, L x n) ∨ ∃ m, ∀ n, m < n → ¬ L x n)
    (plus : X → X → X) (cc : ∀ x y, C x → C y → C (plus x y))
    (ss : ∀ x y, s x = true → s y = true → s (plus x y) = false)
    (dd : ∀ x y, d (plus x y) = o → d x = d y)
    (p j : Nat) (yes : hit C s d o L J p) (no : ¬ hit C s d o L J j) :
    ∃ m, ∀ n, m < n → ¬ hit C s d o L J n := by
  have eq := hitIffGate C s d o L J z cz sz dz lo jo
  have neg : ¬ gate (graph C s d) o L J j := fun h => no ((eq j).mpr h)
  obtain ⟨m,hm⟩ := bounded (graph C s d) o L J depth (collision plus cc ss dd) p j
      ((eq p).mp yes) neg
  exact ⟨m,fun n lt h => hm n lt ((eq n).mp h)⟩

end Mask
end VaughtCheck

#print axioms Verified.VaughtFO.cutoff
#print axioms Verified.VaughtFO.shear
#print axioms VaughtCheck.replace
#print axioms VaughtCheck.commonRepresentative
#print axioms VaughtCheck.finiteTest
#print axioms VaughtCheck.bound
#print axioms VaughtCheck.Mask.hitIffGate
#print axioms VaughtCheck.Mask.bounded
#print axioms VaughtCheck.Mask.realizeBounded
#print axioms VaughtCheck.Mask.realizeAll
#print axioms VaughtCheck.Mask.noUnboundedProper
#print axioms VaughtCheck.Mask.collision
#print axioms VaughtCheck.Mask.boundForOriginalTest

theorem Verified.VaughtFO.pull (X Y Z R : Type) (p : X → Z) (f : X → Y) (q : Z → R) (r : Y → R) (low : Y → Prop) (sub add : Y → Y → Y) (fixup : X → Y → X) (x : X) (y : Y) (z : Z) : p x = z → r y = q z → r (f x) = q (p x) → (r y = r (f x) → low (sub y (f x))) → (low (sub y (f x)) → p (fixup x (sub y (f x))) = p x ∧ f (fixup x (sub y (f x))) = add (f x) (sub y (f x))) → add (f x) (sub y (f x)) = y → p (fixup x (sub y (f x))) = z ∧ f (fixup x (sub y (f x))) = y := by
  intro source target compat diff change cancel
  apply _root_.And.intro
  apply _root_.Eq.trans
  apply _root_.And.left
  apply change
  apply diff
  apply _root_.Eq.trans target
  apply _root_.Eq.symm
  apply _root_.Eq.trans compat
  exact _root_.congrArg q source
  exact source
  apply _root_.Eq.trans
  apply _root_.And.right
  apply change
  apply diff
  apply _root_.Eq.trans target
  apply _root_.Eq.symm
  apply _root_.Eq.trans compat
  exact _root_.congrArg q source
  exact cancel

theorem Verified.VaughtFO.leaf (X Y D E : Type) (P : X → X) (Q : Y → Y) (f : X → D) (t : Y → E) (l r : E → Y) (h g : X → Y) (k : D → E) (x : X) : k (f x) = t (h x) → l (t (h x)) = h x → r (t (h x)) = Q (h x) → l (k (f x)) = g x → r (k (f x)) = g (P x) → h x = g x ∧ g (P x) = Q (g x) := by
  intro commute left right first second
  apply _root_.And.intro
  apply _root_.Eq.symm
  apply _root_.Eq.trans
  exact _root_.Eq.symm first
  apply _root_.Eq.trans
  exact _root_.congrArg l commute
  exact left
  apply _root_.Eq.trans
  exact _root_.Eq.symm second
  apply _root_.Eq.trans
  exact _root_.congrArg r commute
  apply _root_.Eq.trans right
  apply _root_.congrArg Q
  apply _root_.Eq.symm
  apply _root_.Eq.trans
  exact _root_.Eq.symm first
  apply _root_.Eq.trans
  exact _root_.congrArg l commute
  exact left

theorem Verified.VaughtFO.cost (old now n m : Nat) : old ≤ now + m → m ≤ n + 1 → n + (n + 1) < old → n < now := by
  intro shrink bound high
  apply _root_.Nat.lt_of_not_ge
  intro small
  apply _root_.Nat.not_le_of_lt high
  apply _root_.Nat.le_trans shrink
  exact _root_.Nat.add_le_add small bound

-- 后三条工作台声明及下方的独立复核对应二部图分类稿与有限元组附篇。
#print axioms Verified.VaughtFO.pull
#print axioms Verified.VaughtFO.leaf
#print axioms Verified.VaughtFO.cost

namespace VaughtCheck.Quiver

/-- 给出低层校正所需的全部数据。原像与低层截面不经选择公理提取。 -/
structure Square (X Y Z R : Type) where
  p : X → Z
  f : X → Y
  q : Z → R
  r : Y → R
  low : Y → Prop
  sub : Y → Y → Y
  add : Y → Y → Y
  fixup : X → Y → X
  lift : ∀ z, ∃ x, p x = z
  square : ∀ x, r (f x) = q (p x)
  diff : ∀ y b, r y = r b → low (sub y b)
  adjust : ∀ x t, low t → p (fixup x t) = p x ∧ f (fixup x t) = add (f x) t
  cancel : ∀ b y, add b (sub y b) = y
  unique : ∀ x y, p x = p y → f x = f y → x = y

variable {X Y Z R : Type}

-- 覆盖给定的整个拉回且每个原像唯一，写出量词避免选择函数。
theorem pullback (s : Square X Y Z R) (z : Z) (y : Y) :
    s.r y = s.q z ↔
      ∃ x, s.p x = z ∧ s.f x = y ∧
        ∀ v, s.p v = z → s.f v = y → v = x := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := s.lift z
    have hx := Verified.VaughtFO.pull X Y Z R s.p s.f s.q s.r s.low
        s.sub s.add s.fixup u y z hu h (s.square u)
        (s.diff y (s.f u)) (s.adjust u _) (s.cancel _ _)
    exact ⟨_, hx.1, hx.2, fun v h1 h2 =>
        s.unique v _ (h1.trans hx.1.symm) (h2.trans hx.2.symm)⟩
  · intro h
    obtain ⟨x, h1, h2, _⟩ := h
    exact (congrArg s.r h2.symm).trans ((s.square x).trans (congrArg s.q h1))

-- 解码表的核条件。如果任意解码在每一层的资格相同，则逐层存在与公共存在等价。
theorem sameLift {D I : Type} (ok : D → Prop) (K : I → D → Prop)
    (seed : I) (same : ∀ i x y, ok x → ok y → K i x → K i y) :
    (∀ i, ∃ x, ok x ∧ K i x) ↔ ∃ x, ok x ∧ ∀ i, K i x := by
  constructor
  · intro h
    obtain ⟨x, hx, _⟩ := h seed
    refine ⟨x, hx, ?_⟩
    intro i
    obtain ⟨y, hy, ky⟩ := h i
    exact same i y x hy hx ky
  · intro h i
    obtain ⟨x, hx, kx⟩ := h
    exact ⟨x, hx, kx i⟩

-- 叶为源时，全体态射的两个坐标。先由方块给出两个恒等式，再给出反向构造。
theorem leafCriterion {D E : Type} (P : X → X) (Q : Y → Y)
    (f : X → D) (t : Y → E) (l r : E → Y) (h g : X → Y) (k : D → E)
    (fst : ∀ y, l (t y) = y) (snd : ∀ y, r (t y) = Q y)
    (lf : ∀ x, l (k (f x)) = g x) (rt : ∀ x, r (k (f x)) = g (P x))
    (separate : ∀ a b, l a = l b → r a = r b → a = b) :
    (∀ x, k (f x) = t (h x)) ↔
      (∀ x, h x = g x) ∧ (∀ x, g (P x) = Q (g x)) := by
  constructor
  · intro sq
    have facts := fun x => Verified.VaughtFO.leaf X Y D E P Q f t l r h g k x
      (sq x) (fst (h x)) (snd (h x)) (lf x) (rt x)
    exact ⟨fun x => (facts x).1, fun x => (facts x).2⟩
  · intro hpair x
    apply separate
    · exact (lf x).trans ((hpair.1 x).symm.trans (fst _).symm)
    · exact (rt x).trans ((hpair.2 x).trans
        ((congrArg Q (hpair.1 x).symm).trans (snd _).symm))

-- x ↦ (x,Px) 的两式 pp 定义。s 代表把两份坐标合为邻点的操作。
theorem leafRead {D : Type} (P : X → X) (f : X → D) (s : X → X → D)
    (graph : ∀ z, f z = s z (P z))
    (separate : ∀ u v x y, s u v = s x y → u = x ∧ v = y) (a b : X) :
    (∃ x y z, f a = s x y ∧ f b = s y z) ↔ P a = b := by
  constructor
  · intro h
    obtain ⟨x, y, z, ha, hb⟩ := h
    exact (separate a (P a) x y ((graph a).symm.trans ha)).2.trans
      (separate b (P b) y z ((graph b).symm.trans hb)).1.symm
  · intro h
    exact ⟨a, b, P b, (graph a).trans (congrArg (s a) h), graph b⟩

-- 对有限轮，先在非末端部分使用一步，再最多补 n 步；预算递推与阈值相同。
def threshold : Nat → Nat
  | 0 => 0
  | n+1 => threshold n + (threshold n + 1)

theorem budgetFormula (n : Nat) : threshold n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change threshold n + (threshold n + 1) + 1 = _
    rw [Nat.pow_succ, Nat.mul_two, ← ih]
    exact Nat.add_right_comm (threshold n) (threshold n + 1) 1

theorem costStaysHigh (j old now m : Nat) (drop : old ≤ now + m)
    (steps : m ≤ threshold j + 1) (large : threshold (j+1) < old) :
    threshold j < now :=
  Verified.VaughtFO.cost old now (threshold j) m drop steps large

-- Le 指示左边有低代价项而对侧为外部项。分解应先选 x 再量化所有应答 y。
theorem splitExpose {A : Type} (test : Test A) (Le : List A → List A → Nat → Prop)
    (finish : ∀ a b, Le a b 0 → ¬ test a b)
    (split : ∀ a b n, Le a b (n+(n+1)) → ∃ x, ∀ y, Le (x::a) (y::b) n)
    (j : Nat) (a b : List A) (h : Le a b (threshold j)) :
    ¬ BF test (finite j) a b := by
  induction j generalizing a b with
  | zero => exact finish a b h
  | succ j ih =>
    obtain ⟨x, mb⟩ := split a b (threshold j) h
    intro matchable
    change (∀ x, ∃ y, BF test (finite j) (x::a) (y::b)) ∧
          (∀ y, ∃ x, BF test (finite j) (x::a) (y::b)) at matchable
    obtain ⟨y, next⟩ := matchable.1 x
    exact ih _ _ (mb y) next

#print axioms VaughtCheck.Quiver.pullback
#print axioms VaughtCheck.Quiver.sameLift
#print axioms VaughtCheck.Quiver.leafCriterion
#print axioms VaughtCheck.Quiver.leafRead
#print axioms VaughtCheck.Quiver.budgetFormula
#print axioms VaughtCheck.Quiver.costStaysHigh
#print axioms VaughtCheck.Quiver.splitExpose
end VaughtCheck.Quiver

namespace VaughtCheck.Quiver

-- 比较有限表的一轮时，V 可以取为任意有限长度表示元组构成的类型。
-- 这里不把命题 (5) 零级的 Baur–Monk 理论输入伪装成已经形式化的数学库。
variable {V : Type}
def onePlus : Depth → Depth
  | .zero => .succ .zero
  | .succ d => .succ (onePlus d)
  | .lim f => .lim (fun n => onePlus (f n))

theorem shiftBlocks (atomic typed : Test V) (sameTheory : Prop) (pt : V)
    (base : ∀ a b, typed a b ↔ sameTheory ∧ BF atomic (.succ .zero) a b)
    (d : Depth) (a b : List V) :
    BF typed d a b ↔ sameTheory ∧ BF atomic (onePlus d) a b := by
  induction d generalizing a b with
  | zero => exact base a b
  | succ d ih =>
    change ((∀ x, ∃ y, BF typed d (x::a) (y::b)) ∧
            (∀ y, ∃ x, BF typed d (x::a) (y::b))) ↔
      sameTheory ∧ (∀ x, ∃ y, BF atomic (onePlus d) (x::a) (y::b)) ∧
                   (∀ y, ∃ x, BF atomic (onePlus d) (x::a) (y::b))
    constructor
    · intro h
      obtain ⟨y, hy⟩ := h.1 pt
      refine ⟨((ih _ _).mp hy).1, ?_, ?_⟩
      · intro x
        obtain ⟨z, hz⟩ := h.1 x
        exact ⟨z, ((ih _ _).mp hz).2⟩
      · intro z
        obtain ⟨x, hx⟩ := h.2 z
        exact ⟨x, ((ih _ _).mp hx).2⟩
    · intro h
      constructor
      · intro x
        obtain ⟨y, hy⟩ := h.2.1 x
        exact ⟨y, (ih _ _).mpr ⟨h.1, hy⟩⟩
      · intro y
        obtain ⟨x, hx⟩ := h.2.2 y
        exact ⟨x, (ih _ _).mpr ⟨h.1, hx⟩⟩
  | lim f ih =>
    change (∀ n, BF typed (f n) a b) ↔ sameTheory ∧ ∀ n, BF atomic (onePlus (f n)) a b
    constructor
    · intro h
      exact ⟨((ih 0 a b).mp (h 0)).1, fun n => ((ih n a b).mp (h n)).2⟩
    · intro h n
      exact (ih n a b).mpr ⟨h.1, h.2 n⟩

theorem oneFinite (n : Nat) : onePlus (finite n) = .succ (finite n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Depth.succ ih

-- 避免对极限的枚举函数假设外延等式。直接证明该级回溯关系的等价性。
theorem oneOmega {atomic : Test V} (pt : V) (erase : Erases atomic)
    (a b : List V) :
    BF atomic (onePlus omega) a b ↔ BF atomic omega a b := by
  constructor
  · intro h n
    have v : BF atomic (onePlus (finite n)) a b := h n
    rw [oneFinite] at v
    exact trimMove erase pt (finite n) a b v
  · intro h n
    have v : BF atomic (Depth.succ (finite n)) a b := h (n+1)
    change BF atomic (onePlus (finite n)) a b
    rw [oneFinite]
    exact v

theorem absorbOne {atomic : Test V} (pt : V) (erase : Erases atomic)
    (d : Depth) (a b : List V) :
    BF atomic (onePlus (after d)) a b ↔ BF atomic (after d) a b := by
  induction d generalizing a b with
  | zero => exact oneOmega pt erase a b
  | succ d ih =>
    change ((∀ x, ∃ y, BF atomic (onePlus (after d)) (x::a) (y::b)) ∧
            (∀ y, ∃ x, BF atomic (onePlus (after d)) (x::a) (y::b))) ↔
            (∀ x, ∃ y, BF atomic (after d) (x::a) (y::b)) ∧
            (∀ y, ∃ x, BF atomic (after d) (x::a) (y::b))
    constructor
    · intro h
      constructor
      · intro x
        obtain ⟨y, hy⟩ := h.1 x
        exact ⟨y, (ih _ _).mp hy⟩
      · intro y
        obtain ⟨x, hx⟩ := h.2 y
        exact ⟨x, (ih _ _).mp hx⟩
    · intro h
      constructor
      · intro x
        obtain ⟨y, hy⟩ := h.1 x
        exact ⟨y, (ih _ _).mpr hy⟩
      · intro y
        obtain ⟨x, hx⟩ := h.2 y
        exact ⟨x, (ih _ _).mpr hx⟩
  | lim f ih =>
    exact ⟨fun h n => (ih n a b).mp (h n), fun h n => (ih n a b).mpr (h n)⟩

theorem typedEqualsAtomic (atomic typed : Test V) (sameTheory : Prop)
    (pt : V) (erase : Erases atomic)
    (base : ∀ a b, typed a b ↔ sameTheory ∧ BF atomic (.succ .zero) a b)
    (fo : ∀ a b, BF atomic omega a b → sameTheory)
    (d : Depth) (a b : List V) :
    BF typed (after d) a b ↔ BF atomic (after d) a b := by
  have shift := shiftBlocks atomic typed sameTheory pt base (after d) a b
  have absorbed := absorbOne pt erase d a b
  constructor
  · intro h
    exact absorbed.mp (shift.mp h).2
  · intro h
    exact shift.mpr ⟨fo a b (floorOmega erase pt d a b h), absorbed.mpr h⟩

-- 给定附篇 (2)、(3) 在所选两组标记上的准确接口和表示论输入，推出 (1)。
-- 「common」包括 pp 零级、内部极限维数、末端余维阈值。两边的阈值在此同为 ω+d。
theorem translate {M : Type} (raw pp : Test M)
    (atomic typed : Test V) (sameTheory : Prop)
    (pt : V) (erase : Erases atomic)
    (base : ∀ a b, typed a b ↔ sameTheory ∧ BF atomic (.succ .zero) a b)
    (fo : ∀ a b, BF atomic omega a b → sameTheory)
    (d : Depth) (a b : List V) (x y : List M) (common : Prop)
    (plain : BF raw (after (after d)) x y ↔ common ∧ BF typed (after d) a b)
    (enriched : BF pp (after d) x y ↔ common ∧ BF atomic (after d) a b) :
    BF raw (after (after d)) x y ↔ BF pp (after d) x y := by
  have e := typedEqualsAtomic atomic typed sameTheory pt erase base fo d a b
  constructor
  · intro h
    have u := plain.mp h
    exact enriched.mpr ⟨u.1, e.mp u.2⟩
  · intro h
    have u := enriched.mp h
    exact plain.mpr ⟨u.1, e.mpr u.2⟩

#print axioms VaughtCheck.Quiver.shiftBlocks
#print axioms VaughtCheck.Quiver.oneFinite
#print axioms VaughtCheck.Quiver.oneOmega
#print axioms VaughtCheck.Quiver.absorbOne
#print axioms VaughtCheck.Quiver.typedEqualsAtomic
#print axioms VaughtCheck.Quiver.translate
end VaughtCheck.Quiver

-- 追加六项工作台原始归档声明。

theorem Verified.VaughtFO.sectionLift (X V : Type) (P K Pos : X → Prop) (p : X → V) (add : X → X → X) (plus sub : V → V → V) (y u : X) (d : V) : P y → K u → (P y → K u → P (add y u)) → (P (add y u) → Pos (add y u)) → p u = sub d (p y) → p (add y u) = plus (p y) (p u) → plus (p y) (sub d (p y)) = d → Pos (add y u) ∧ p (add y u) = d := by
  intro lift kernel fiber allpos corr hom cancel
  apply _root_.And.intro
  exact allpos (fiber lift kernel)
  apply _root_.Eq.trans hom
  apply _root_.Eq.trans
  exact _root_.congrArg (plus (p y)) corr
  exact cancel

#print axioms Verified.VaughtFO.sectionLift

theorem Verified.VaughtFO.root (W : Type) (D P Q : W → W) (add : W → W → W) (A : W → Prop) (w h y z : W) : D w = y → D h = z → Q h = z → add (D w) z = D w → add (Q w) z = Q w → D (add w h) = add (D w) (D h) → P (add w h) = add (P w) (P h) → Q (add w h) = add (Q w) (Q h) → ¬ A (add (P w) (P h)) → ¬ A (Q w) → D (add w h) = y ∧ ¬ A (P (add w h)) ∧ ¬ A (Q (add w h)) := by
  intro root dh qh dz qz dsum psum qsum np nq
  apply _root_.And.intro
  apply _root_.Eq.trans dsum
  apply _root_.Eq.trans
  exact _root_.congrArg (add (D w)) dh
  exact _root_.Eq.trans dz root
  apply _root_.And.intro
  intro badp
  apply np
  apply _root_.Eq.mp
  exact _root_.congrArg A psum
  exact badp
  intro badq
  apply nq
  apply _root_.Eq.mp
  exact _root_.congrArg A qz
  apply _root_.Eq.mp
  apply _root_.congrArg A
  exact _root_.congrArg (add (Q w)) qh
  apply _root_.Eq.mp
  exact _root_.congrArg A qsum
  exact badq

#print axioms Verified.VaughtFO.root

theorem Verified.VaughtFO.code (B W : Type) (initialPart : B → W → Prop) (put : B → B → B) (encode : B → W) (readTail : W → B) (higher : W → W → Prop) (matchPair : W → W → W → W → Prop) (same : W → W → Prop) (a b x : B) (c : W) : same (encode a) (encode b) → (same (encode a) (encode b) → higher (encode a) (encode b)) → (higher (encode a) (encode b) → matchPair (encode a) (encode (put a x)) (encode b) c) → (matchPair (encode a) (encode (put a x)) (encode b) c → initialPart b c ∧ same (encode (put a x)) c) → (initialPart b c → c = encode (put b (readTail c))) → same (encode (put a x)) (encode (put b (readTail c))) := by
  intro start stable step forget decode
  apply _root_.Eq.mp
  apply _root_.congrArg (same (encode (put a x)))
  apply decode
  exact _root_.And.left (forget (step (stable start)))
  exact _root_.And.right (forget (step (stable start)))

#print axioms Verified.VaughtFO.code

theorem Verified.VaughtFO.limit (X Y : Type) (a : Nat → X → X) (b : Nat → Y → Y) (f : X → Y) (g : Y → X) (PX : X → Prop) (PY : Y → Prop) (n : Nat) (x u : X) (v : Y) : g (f x) = x → (PX u → PY (f u)) → (PY v → PX (g v)) → (b n (f u) = f (a n u)) → (a n (g v) = g (b n v)) → ((PX u ∧ a n u = x) → PY (f u) ∧ b n (f u) = f x) ∧ ((PY v ∧ b n v = f x) → PX (g v) ∧ a n (g v) = x) := by
  intro retract hp hq hf hg
  constructor
  intro h
  constructor
  exact hp h.left
  apply _root_.Eq.trans hf
  exact _root_.congrArg f h.right
  intro h
  constructor
  exact hq h.left
  apply _root_.Eq.trans hg
  apply _root_.Eq.trans
  exact _root_.congrArg g h.right
  exact retract

#print axioms Verified.VaughtFO.limit

theorem Verified.VaughtFO.threshold (i j : Nat) : ((i + Nat.succ i ≤ i + j) ↔ i < j) ∧ ¬ (i + Nat.succ i ≤ i + i) := by
  constructor
  constructor
  intro h
  apply _root_.Or.elim (Nat.lt_or_ge i j)
  intro lt
  exact lt
  intro le
  apply _root_.False.elim
  apply _root_.Nat.not_succ_le_self (i + i)
  exact _root_.Nat.le_trans h (Nat.add_le_add_left le i)
  intro h
  exact _root_.Nat.add_le_add_left (Nat.succ_le_of_lt h) i
  intro h
  exact _root_.Nat.not_succ_le_self (i + i) h

#print axioms Verified.VaughtFO.threshold

theorem Verified.VaughtFO.cross (A B : Type) (P Q f : A → A) (L H : A → A → B) (k : B → B) (x : A) (z : B) : (L x (P x) = z) → (H (f x) (f (P x)) = z → f (P x) = Q (f x)) → (H (f x) (f (P x)) = k (L x (P x))) → k z = z → f (P x) = Q (f x) := by
  intro source recover commute zero
  apply recover
  apply _root_.Eq.trans commute
  apply _root_.Eq.trans
  exact _root_.congrArg k source
  exact zero

#print axioms Verified.VaughtFO.cross

-- 独立的带全称量词版本。
theorem Verified.VaughtFO.height (X Y : Type) (P : X → Prop) (Q : Y → Prop) (a : Nat → X → X) (b : Nat → Y → Y) (f : X → Y) (g : Y → X) (x : X) : (∀ u, P u → Q (f u)) → (∀ v, Q v → P (g v)) → (∀ n u, b n (f u) = f (a n u)) → (∀ n v, a n (g v) = g (b n v)) → g (f x) = x → ((∀ n, ∃ u, P u ∧ a n u = x) ↔ (∀ n, ∃ v, Q v ∧ b n v = f x)) := by
  intro fp gq hf hg retract
  constructor
  intro old n
  apply _root_.Exists.elim (old n)
  intro u pair
  apply _root_.Exists.intro (f u)
  constructor
  exact fp u pair.left
  apply _root_.Eq.trans (hf n u)
  exact _root_.congrArg f pair.right
  intro lifted n
  apply _root_.Exists.elim (lifted n)
  intro v pair
  apply _root_.Exists.intro (g v)
  constructor
  exact gq v pair.left
  apply _root_.Eq.trans (hg n v)
  apply _root_.Eq.trans (_root_.congrArg g pair.right)
  exact retract

#print axioms Verified.VaughtFO.height

theorem Verified.VaughtFO.graph (A B : Type) (P Q f : A → A) (s t : A → A → B) (z : B) (h : B → B) : (∀ x, s x (P x) = z) → (∀ x y, t x y = z → y = Q x) → (∀ x y, t (f x) (f y) = h (s x y)) → h z = z → ∀ x, f (P x) = Q (f x) := by
  intro left right intertwine zero x
  apply right (f x) (f (P x))
  apply _root_.Eq.trans (intertwine x (P x))
  apply _root_.Eq.trans (_root_.congrArg h (left x))
  exact zero

#print axioms Verified.VaughtFO.graph

namespace VaughtCheck.Layers

-- 用逐元有限高度给出定义在全群上的一对互逆函数。
structure Tower (X Y : Type) where
  hx : X → Nat
  hy : Y → Nat
  f : Nat → X → Y
  g : Nat → Y → X
  upF : ∀ n m x, hx x ≤ n → n ≤ m → f m x = f n x
  upG : ∀ n m y, hy y ≤ n → n ≤ m → g m y = g n y
  keepF : ∀ n x, hx x ≤ n → hy (f n x) ≤ n
  keepG : ∀ n y, hy y ≤ n → hx (g n y) ≤ n
  invL : ∀ n x, hx x ≤ n → g n (f n x) = x
  invR : ∀ n y, hy y ≤ n → f n (g n y) = y

variable {X Y : Type}

def forward (a : Tower X Y) (x : X) := a.f (a.hx x) x
def backward (a : Tower X Y) (y : Y) := a.g (a.hy y) y

theorem restrictF (a : Tower X Y) (x : X) (n : Nat) (h : a.hx x ≤ n) :
    forward a x = a.f n x := (a.upF _ _ _ (Nat.le_refl _) h).symm

theorem restrictG (a : Tower X Y) (y : Y) (n : Nat) (h : a.hy y ≤ n) :
    backward a y = a.g n y := (a.upG _ _ _ (Nat.le_refl _) h).symm

theorem leftInverse (a : Tower X Y) (x : X) : backward a (forward a x) = x := by
  have h := Nat.le_refl (a.hx x)
  exact (restrictG a _ _ (a.keepF _ x h)).trans (a.invL _ x h)

theorem rightInverse (a : Tower X Y) (y : Y) : forward a (backward a y) = y := by
  have h := Nat.le_refl (a.hy y)
  exact (restrictF a _ _ (a.keepG _ y h)).trans (a.invR _ y h)

theorem preserveBinary (a : Tower X Y) (p : X → X → X) (q : Y → Y → Y)
    (law : ∀ n x y, a.hx x ≤ n → a.hx y ≤ n → a.f n (p x y) = q (a.f n x) (a.f n y))
    (x y : X) : forward a (p x y) = q (forward a x) (forward a y) := by
  let m := a.hx x + a.hx y
  let n := a.hx (p x y) + m
  have sx : a.hx x ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have sy : a.hx y ≤ n := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  exact (restrictF a (p x y) n (Nat.le_add_right _ _)).trans
    ((law n x y sx sy).trans ((congrArg (fun z => q z (a.f n y)) (restrictF a x n sx).symm).trans (congrArg (q (forward a x)) (restrictF a y n sy).symm)))

theorem preserveUnary (a : Tower X Y) (p : X → X) (q : Y → Y)
    (law : ∀ n x, a.hx x ≤ n → a.f n (p x) = q (a.f n x))
    (x : X) : forward a (p x) = q (forward a x) := by
  let n := a.hx x + a.hx (p x)
  have sx : a.hx x ≤ n := Nat.le_add_right _ _
  exact (restrictF a (p x) n (Nat.le_add_left _ _)).trans
    ((law n x sx).trans (congrArg q (restrictF a x n sx).symm))

theorem uniqueLimit (a : Tower X Y) (g : X → Y)
    (agrees : ∀ n x, a.hx x ≤ n → g x = a.f n x) (x : X) :
    g x = forward a x := agrees _ x (Nat.le_refl _)

-- 整层节点在所有更高层可各自延拓，故对任意有限高度的存在见证保真。
theorem preserveAmbient (W Z : Type) (P : W → Prop) (Q : Z → Prop)
    (h : W → Nat) (k : Z → Nat)
    (transfer : ∀ n,
      (∀ w, h w ≤ n → P w → ∃ z, Q z) ∧ (∀ z, k z ≤ n → Q z → ∃ w, P w)) :
    (∃ w, P w) ↔ ∃ z, Q z := by
  constructor
  · intro e
    exact Exists.elim e fun w pw => (transfer (h w)).left w (Nat.le_refl _) pw
  · intro e
    exact Exists.elim e fun z qz => (transfer (k z)).right z (Nat.le_refl _) qz

-- 每个有限初段都可以严格下降，但不存在全长自然数下降列。
theorem anyLength (m : Nat) :
    ∃ b : Nat → Nat, ∀ j, j < m → b (Nat.succ j) < b j := by
  induction m with
  | zero =>
    exact ⟨fun _ => 0, fun j t => False.elim (Nat.not_lt_zero j t)⟩
  | succ m ih =>
    apply Exists.elim ih
    intro v hv
    refine ⟨fun j => Nat.casesOn j (Nat.succ (v 0)) v, ?_⟩
    intro j h
    cases j with
    | zero => exact Nat.lt_succ_self (v 0)
    | succ j => exact hv j (Nat.lt_of_succ_lt_succ h)

theorem noInfinite (b : Nat → Nat) (dec : ∀ j, b (Nat.succ j) < b j) : False := by
  have low : ∀ n, b n + n ≤ b 0 := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have t : Nat.succ (b (Nat.succ n)) + n ≤ b n + n := Nat.add_le_add_right (dec n) n
      rw [Nat.succ_add] at t
      exact Nat.le_trans t ih
  have h := Nat.le_trans (Nat.le_add_left (Nat.succ (b 0)) (b (Nat.succ (b 0)))) (low _)
  exact Nat.not_succ_le_self _ h

#print axioms VaughtCheck.Layers.restrictF
#print axioms VaughtCheck.Layers.restrictG
#print axioms VaughtCheck.Layers.leftInverse
#print axioms VaughtCheck.Layers.rightInverse
#print axioms VaughtCheck.Layers.preserveBinary
#print axioms VaughtCheck.Layers.preserveUnary
#print axioms VaughtCheck.Layers.uniqueLimit
#print axioms VaughtCheck.Layers.preserveAmbient
#print axioms VaughtCheck.Layers.anyLength
#print axioms VaughtCheck.Layers.noInfinite
end VaughtCheck.Layers
