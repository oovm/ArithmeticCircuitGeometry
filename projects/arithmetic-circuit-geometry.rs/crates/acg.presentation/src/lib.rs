//! ACG textbook figures rendered with Boost Plotter.
use plotter_scene::{
    Color, DisplayScene, NodeKind, Point, Rect, SceneNode, SemanticRole as Role, ShapeStyle, Size, SourceRef, TextAnchor,
    TextStyle,
};

const INK: Color = Color::rgb(23, 43, 58);
const MUTED: Color = Color::rgb(72, 92, 105);
const TEAL: Color = Color::rgb(0, 106, 96);
const RED: Color = Color::rgb(166, 55, 32);
const LINE: Color = Color::rgb(191, 205, 211);
const PAPER: Color = Color::rgb(255, 255, 255);

/// A checked observation supplied by the experiment layer.
pub struct EqualityRow {
    pub alice: usize,
    pub message: usize,
    pub expected: bool,
}

struct Row {
    input: String,
    message: String,
    required: bool,
}

fn format_rows(rows: &[EqualityRow], bits: usize) -> Vec<Row> {
    rows.iter()
        .map(|row| Row {
            input: format!("{:02b}", row.alice),
            message: format!("{:0bits$b}", row.message),
            required: row.expected,
        })
        .collect()
}

struct Plate(DisplayScene);

impl Plate {
    fn draw(&mut self, key: &str, role: Role, kind: NodeKind) {
        self.0.push(
            SceneNode::new(kind)
                .with_id(format!("eq2-{key}"))
                .with_role(role)
                .with_source(SourceRef::element(format!("eq2/{key}"))),
        );
    }

    fn label(&mut self, key: &str, x: f64, y: f64, text: &str, size: f64, color: Color, anchor: TextAnchor) {
        let style = TextStyle {
            font_family: Some("Segoe UI, Microsoft YaHei, Noto Sans CJK SC, sans-serif".into()),
            font_size: size,
            font_weight: Some(if size >= 20.0 { 600 } else { 400 }),
            fill: Some(color),
            text_anchor: anchor,
            ..Default::default()
        };
        self.draw(
            key,
            if size >= 22.0 { Role::Title } else { Role::Label },
            NodeKind::Text { position: Point::new(x, y), text: text.into(), style },
        );
    }

    fn line(&mut self, key: &str, a: (f64, f64), b: (f64, f64), color: Color, width: f64) {
        self.draw(
            key,
            Role::Edge,
            NodeKind::Line { from: Point::new(a.0, a.1), to: Point::new(b.0, b.1), style: ShapeStyle::stroked(color, width) },
        );
    }

    fn panel(&mut self, left: f64, width: u8, title: &str, rows: &[Row]) {
        use TextAnchor::{Middle, Start};
        let key = format!("send-{width}");
        let collision = rows.iter().any(|r| rows.iter().any(|s| r.message == s.message && r.required != s.required));
        let ink = if collision { RED } else { TEAL };
        self.label(&key, left, 118., title, 22., ink, Start);
        for (i, (x, name)) in [(48., "Alice 输入"), (196., "所发消息"), (358., "正确答案")].into_iter().enumerate() {
            self.label(&format!("{key}-head-{i}"), left + x, 162., name, 16., MUTED, Middle);
        }
        let y = |i: usize| 204. + 54. * i as f64;
        for (i, r) in rows.iter().enumerate() {
            let row = format!("{key}-{}", r.input);
            let first = rows.iter().position(|s| s.message == r.message).unwrap();
            let last = rows.iter().rposition(|s| s.message == r.message).unwrap();
            let mid = (y(first) + y(last)) / 2.;
            let conflict = rows.iter().any(|s| s.message == r.message && s.required != r.required);
            let color = if conflict {
                RED
            } else if collision {
                MUTED
            } else {
                TEAL
            };
            self.label(&format!("{row}-input"), left + 48., y(i) + 7., &r.input, 21., INK, Middle);
            self.line(&format!("{row}-encode"), (left + 79., y(i)), (left + 163., mid), color, 2.);
            if i == first {
                let id = format!("{key}-msg-{}", r.message);
                self.draw(
                    &id,
                    Role::Node,
                    NodeKind::RoundedRect {
                        rect: Rect::new(left + 163., mid - 18., 66., 36.),
                        radius: 5.,
                        style: ShapeStyle::filled(color),
                    },
                );
                self.label(&format!("{id}-value"), left + 196., mid + 7., &r.message, 20., PAPER, Middle);
            }
            self.line(&format!("{row}-target"), (left + 229., mid), (left + 310., y(i)), color, 2.);
            self.label(
                &format!("{row}-verdict"),
                left + 358.,
                y(i) + 7.,
                if r.required { "相等" } else { "不等" },
                18.,
                color,
                Middle,
            );
        }
        let note = if collision {
            "同一条消息 0 要求两个相反的答案。"
        } else {
            "四条不同消息，逐一比较即可判定。"
        };
        self.label(&format!("{key}-note"), left, 425., note, 18., ink, Start);
    }
}

/// Render the two-bit equality comparison from checked records.
pub fn equality_plate(full: &[EqualityRow; 4], short: &[EqualityRow; 4]) -> Result<String, plotter_scene::SceneError> {
    use TextAnchor::Start;
    let mut plate = Plate(DisplayScene::new(Size::new(960., 474.)));
    plate.draw(
        "paper",
        Role::Background,
        NodeKind::Rect { rect: Rect::new(0., 0., 960., 474.), style: ShapeStyle::filled(PAPER) },
    );
    plate.label("title", 40., 48., "两位相等性：少发一位会怎样？", 28., INK, Start);
    plate.label("scope", 920., 47., "固定 Bob 的输入为 00", 18., MUTED, TextAnchor::End);
    plate.line("rule", (40., 75.), (920., 75.), LINE, 1.);
    plate.line("divider", (480., 101.), (480., 434.), LINE, 1.);
    plate.panel(40., 2, "完整发送  ·  2 比特", &format_rows(full, 2));
    plate.panel(520., 1, "只发首位  ·  1 比特", &format_rows(short, 1));
    plate.0.validate()?;
    plate.0.to_svg()
}
